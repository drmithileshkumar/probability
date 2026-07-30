/-
Copyright (c) 2026 quantum. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: quantum
-/

import Probability.Basic

/-!
# Finite probability spaces

Before treating the general (possibly infinite) case, this module specializes to sample
spaces with finitely many outcomes. On a finite `Ω`, closure under complements and finite
unions already forces closure under countable unions, so a probability measure can be built
directly from an algebra of sets, without needing the full σ-algebra machinery.
-/

namespace Probability

/-- A finite probability space is a probability triple (Ω, 𝒜, P) where Ω has finitely many
outcomes, 𝒜 is an algebra of subsets of Ω, and P is a probability measure on (Ω, 𝒜). -/
structure FiniteProbabilitySpace where
  /-- The underlying sample space of outcomes. -/
  Ω : Type
  /-- `Ω` has only finitely many outcomes. -/
  [finite : Finite Ω]
  /-- The collection of events on the sample space. -/
  events : Set (Event Ω)
  /-- The collection of events forms an event space. -/
  isEventSpace : IsEventSpace Ω events
  /-- The probability measure on the events. -/
  P : Set Ω → ℝ
  /-- `P` is a probability measure on `events`. -/
  isProbabilityMeasure : IsProbabilityMeasure Ω events P

end Probability
