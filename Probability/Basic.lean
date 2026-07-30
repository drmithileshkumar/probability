/-
Copyright (c) 2026 quantum. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: quantum
-/

import Mathlib

/-!
# Probability foundations

This module defines the basic objects of a probability space directly,
without relying on mathlib's measure-theoretic infrastructure.
It introduces a custom `IsEventSpace`, an event space, and a simple
probability measure structure.
-/

namespace Probability

/-- A sample space is the underlying type of outcomes. -/
abbrev SampleSpace (Ω : Type) := Ω

/-- An event is any subset of the sample space. -/
abbrev Event (Ω : Type) := Set Ω

/-- A collection of events on a sample space is an algebra of sets if it is closed under
complement and finite unions. -/
structure IsEventSpace (Ω : Type) (events : Set (Event Ω)) : Prop where
  /-- The empty set is an event. -/
  empty : ∅ ∈ events
  /-- Closed under complements. -/
  comp : ∀ s, s ∈ events → sᶜ ∈ events
  /-- Closed under finite unions. -/
  union : ∀ s t, s ∈ events → t ∈ events → s ∪ t ∈ events

/-- An event `A` in an event space is atomic if it is nonempty and no other nonempty event
is a proper subset of it. -/
def IsAtomicEvent (Ω : Type) (events : Set (Event Ω)) (A : Event Ω) : Prop :=
  A ∈ events ∧ A ≠ ∅ ∧ ∀ B ∈ events, B ⊂ A → B = ∅

/-- A set of events is an atomic generator of an event space if it partitions the sample
space and every event in it is atomic. -/
structure IsAtomicGenerator (Ω : Type) (events : Set (Event Ω)) (generator : Set (Event Ω)) :
    Prop where
  /-- Every event in the generator belongs to the event space. -/
  subset : generator ⊆ events
  /-- Every event in the generator is atomic. -/
  atomic : ∀ A ∈ generator, IsAtomicEvent Ω events A
  /-- The generator partitions the sample space. -/
  partition : Setoid.IsPartition generator

/-- An event space is closed under (finite) intersections. -/
theorem IsEventSpace.inter {Ω : Type} {events : Set (Event Ω)} (h : IsEventSpace Ω events)
    {A B : Event Ω} (hA : A ∈ events) (hB : B ∈ events) : A ∩ B ∈ events := by
  have := h.comp _ (h.union _ _ (h.comp A hA) (h.comp B hB))
  simpa [Set.compl_union] using this

/-- Every event is the union of the events of an atomic generator that it contains. -/
theorem IsAtomicGenerator.eq_sUnion {Ω : Type} {events generator : Set (Event Ω)}
    (hE : IsEventSpace Ω events) (hG : IsAtomicGenerator Ω events generator)
    {A : Event Ω} (hA : A ∈ events) :
    A = ⋃₀ {B ∈ generator | B ⊆ A} := by
  apply Set.Subset.antisymm
  · intro ω hω
    obtain ⟨B, ⟨hBmem, hωB⟩, -⟩ := hG.partition.2 ω
    have hBevents : B ∈ events := hG.subset hBmem
    have hsub : B ∩ A ⊆ B := Set.inter_subset_left
    have hBA : B ⊆ A := by
      by_cases heq : B ∩ A = B
      · exact Set.inter_eq_left.mp heq
      · exfalso
        have hCevents : B ∩ A ∈ events := hE.inter hBevents hA
        have hCproper : B ∩ A ⊂ B := hsub.ssubset_of_ne heq
        have hCempty : B ∩ A = ∅ := (hG.atomic B hBmem).2.2 (B ∩ A) hCevents hCproper
        exact absurd hCempty (Set.nonempty_iff_ne_empty.mp ⟨ω, hωB, hω⟩)
    exact Set.mem_sUnion.2 ⟨B, ⟨hBmem, hBA⟩, hωB⟩
  · intro ω hω
    obtain ⟨B, ⟨-, hBA⟩, hωB⟩ := Set.mem_sUnion.1 hω
    exact hBA hωB

/-- A collection of events on a sample space is a σ-algebra if it is closed under
complement and countable unions. -/
structure IsSigmaAlgebra (Ω : Type) (events : Set (Event Ω)) : Prop where
  /-- The empty set is an event. -/
  empty : ∅ ∈ events
  /-- Closed under complements. -/
  compl : ∀ s, s ∈ events → sᶜ ∈ events
  /-- Closed under countable unions. -/
  union : ∀ (f : ℕ → Event Ω), (∀ n, f n ∈ events) → (⋃ n, f n) ∈ events

/-- A σ-algebra contains the whole space. -/
theorem IsSigmaAlgebra.univ_mem {Ω : Type} {events : Set (Event Ω)}
    (h : IsSigmaAlgebra Ω events) : Set.univ ∈ events := by
  simpa using h.compl ∅ h.empty

/-- A σ-algebra is closed under finite unions. -/
theorem IsSigmaAlgebra.union₂ {Ω : Type} {events : Set (Event Ω)}
    (h : IsSigmaAlgebra Ω events) {A B : Event Ω} (hA : A ∈ events) (hB : B ∈ events) :
    A ∪ B ∈ events := by
  have hf : ∀ n, (if n = 0 then A else B) ∈ events := fun n => by split <;> assumption
  have hU := h.union (fun n => if n = 0 then A else B) hf
  have heq : (⋃ n, if n = 0 then A else B) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hx⟩
      split at hx
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rwa [heq] at hU

/-- `P` is a probability measure on the σ-algebra `events`. Like mathlib's `Measure`, `P` is a
total function on all subsets of `Ω`; its value outside `events` is unconstrained junk,
so that `P A` can be written for any `A` without carrying a membership proof. -/
structure IsProbabilityMeasure (Ω : Type) (events : Set (Event Ω)) (P : Set Ω → ℝ) : Prop where
  /-- Events have measure in [0, 1]. -/
  unit : ∀ A ∈ events, P A ∈ Set.Icc (0 : ℝ) 1
  /-- The empty set has measure zero. -/
  P0 : P ∅ = 0
  /-- The whole space has measure one. -/
  P1 : P Set.univ = 1
  /-- Finite additivity on disjoint events. -/
  add : ∀ {A B : Set Ω}, A ∈ events → B ∈ events → A ∩ B = ∅ →
    P (A ∪ B) = P A + P B

/-- A probability space is a probability triple (Ω, ℱ, P) consisting of:
  - A sample space Ω of possible outcomes
  - An event space (σ-algebra) ℱ on Ω
  - A probability measure P on ℱ
-/
structure ProbabilitySpace where
  /-- The underlying sample space of outcomes. -/
  Ω : Type
  /-- The collection of events on the sample space. -/
  events : Set (Event Ω)
  /-- The collection of events forms a σ-algebra. -/
  isSigmaAlgebra : IsSigmaAlgebra Ω events
  /-- The probability measure on the event space. -/
  P : Set Ω → ℝ
  /-- `P` is a probability measure on `events`. -/
  isProbabilityMeasure : IsProbabilityMeasure Ω events P

end Probability
