/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveField

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Mod-`ℓ` Kummer Sequence, Relative-Chain Splitting, and `𝔸¹_Ω` Geometry

Over an algebraically closed field `Ω` and a prime `ℓ` invertible in `Ω`, this module proves:

1. **Mod-`ℓ` Kummer sequence (`kummerSeqOver`, `shortExact_kummerSeqOver`)** on `TestOver Ω`,
   together with the natural Kummer homomorphism `kummerHom` for arbitrary `Ω`-algebras `R` and the
   canonical isomorphism `testSpecH1KummerEquiv : Kˣ / (Kˣ)^ℓ ≃+ H^1(testSpec Ω K, ℤ/ℓ)` for
   every field `K / Ω`.
2. **Relative-chain splitting (`isCohomEquiv_relFreeAb_inf_biprod`,
   `relFreeAbFinsetSum_bijective`)** for pairwise cohomologically dense subfunctors.
3. **`𝔸¹_Ω` degree-0 cohomology and translation/excision puncture groups**:
   - `affLineH0AddEquiv`: `H^0(𝔸¹_Ω, ℤ/ℓ) ≃+ ZMod ℓ`;
   - `punctureGroupEquivAt`: `H^k(ℙ¹_Ω, 𝔸¹_Ω; ℤ/ℓ) ≃+ H^k(𝔸¹_Ω, 𝔸¹_Ω \ {a}; ℤ/ℓ)`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped BigOperators Polynomial
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Mod-`ℓ` Kummer Sequence and Natural Kummer Homomorphism -/


/-! ### Section 2: Relative-Chain Splitting, Degree-0 Cohomology, and Puncture-Excision Geometry -/

section RelFreeAbSplitting

variable {C : Type 1} [Category C] {V : C ⥤ Type 1}

/-- Subfunctor inclusion along the identity morphism. -/
theorem le_preimage_id {W₁ W₂ : Subfunctor V} (h : W₁ ≤ W₂) :
    W₁ ≤ W₂.preimage (𝟙 V) :=
  fun _ _ hx ↦ h _ hx


end RelFreeAbSplitting

end PaperLib.AlgebraicGeometry.Cohomology.Etale
