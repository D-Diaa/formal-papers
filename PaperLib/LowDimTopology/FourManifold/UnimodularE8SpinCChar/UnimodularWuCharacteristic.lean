/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Pi
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Unimodular
import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.UnitNorm
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Characteristic
import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import TauCeti.LinearAlgebra.IntegralLattice.Scaling
import TauCeti.LinearAlgebra.IntegralLattice.Unit
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary

/-!
# Unimodular Lattices, Van der Blij's Theorem, `E₈`, and Indefinite Odd Classification

This module develops foundational results on unimodular integral lattices over `ℤ` using the
`TauCeti.IntegralLattice` framework under standard Lean axioms:

1. **Wu / Spinᶜ characteristic vectors and Van der Blij's theorem**: existence and coset structure
   of characteristic vectors on unimodular lattices, congruence of `L.integralNorm w` with
   `L.sigPos - L.sigNeg` modulo `8`, and divisibility `8 ∣ L.sigPos - L.sigNeg` for even
   unimodular lattices.
2. **Metabolic stabilization, `E₈`, and hyperbolic planes**: for every even unimodular lattice `L`,
   `L ⊕ (-L)` is isometric to an orthogonal sum of hyperbolic planes `H`, yielding
   `E₈ ⊕ (-E₈) ≅ 8H`, the four-manifold stabilization identity `⟨1⟩ ⊕ (-E₈) ≅ ⟨1⟩ ⊕ 8⟨-1⟩`, and
   the splitting identities `H ⊕ ⟨1⟩ ≅ 2⟨1⟩ ⊕ ⟨-1⟩` and `H ⊕ ⟨-1⟩ ≅ 2⟨-1⟩ ⊕ ⟨1⟩`.
3. **Classification of indefinite odd unimodular lattices**: every indefinite odd unimodular
   lattice `L` is isometric to `p⟨1⟩ ⊕ q⟨-1⟩` where `p = L.sigPos` and `q = L.sigNeg`, proved
   by strong induction on rank using Hasse–Minkowski isotropy for rank `≥ 5`, Minkowski's convex
   body theorem for ranks `3, 4`, and rational isotropic vectors for rank `2`.
-/

public section

namespace LowDimTopology.PachnerWuTrisection

open Module MeasureTheory
open TauCeti.IntegralLattice
open scoped TensorProduct Matrix

universe u v

/-! ## Part 1: Wu / Spinᶜ Characteristic Vectors and Van der Blij's Theorem -/

/-- **Van der Blij's theorem**: for any unimodular lattice `L` and any characteristic vector
`w : L`, `L.integralNorm w ≡ L.sigPos - L.sigNeg [ZMOD 8]`. -/
theorem characteristicElement_sigCongr_modEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) {w : L}
    (hw : L.IsCharacteristicVector w) :
    L.integralNorm w ≡ (L.sigPos : ℤ) - (L.sigNeg : ℤ) [ZMOD 8] :=
  (TauCeti.IntegralLattice.vanDerBlij L hUni hw).symm

/-- **Even unimodular signature congruence**: if `L` is even and unimodular, then `8` divides
`L.sigPos - L.sigNeg`. -/
theorem vanDerBlij_evenUnimodular_sigModEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hEven : L.IsEven) (hUni : L.IsUnimodular) :
    (8 : ℤ) ∣ (L.sigPos : ℤ) - (L.sigNeg : ℤ) := by
  have h := characteristicElement_sigCongr_modEight hUni
    (L.isEven_iff_isCharacteristicVector_zero.mp hEven)
  rw [integralNorm_zero] at h; exact Int.modEq_zero_iff_dvd.mp h.symm

/-! ## Part 2: E₈, Negative E₈, Hyperbolic Planes, and `⟨1⟩ ⊕ (-E₈) ≅ ⟨1⟩ ⊕ 8⟨-1⟩` -/

private lemma isUnimodular_neg {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) : (-L).IsUnimodular := by
  rw [isUnimodular_iff_isUnit_determinant, determinant_neg]
  exact (isUnit_neg_one.pow _).mul ((isUnimodular_iff_isUnit_determinant L).mp hUni)

private lemma isUnimodular_sigNull_eq_zero {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) : L.sigNull = 0 := by
  by_contra hpos
  exact (L.isDegenerate_iff_not_nondegenerate.mp
    (L.isDegenerate_iff_sigNull_pos.mpr (Nat.pos_of_ne_zero hpos))) hUni.nondegenerate

private lemma isUnimodular_finrank_eq_sigPos_add_sigNeg {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) :
    Module.finrank ℤ L = L.sigPos + L.sigNeg := by
  rw [L.finrank_carrier, ← L.signature_sum_eq_finrank, isUnimodular_sigNull_eq_zero hUni, add_zero]

private lemma isIndefinite_iff_sigPos_pos_and_sigNeg_pos {V : Type u} [AddCommGroup V]
    [Module ℚ V] (L : TauCeti.IntegralLattice V) :
    L.IsIndefinite ↔ 0 < L.sigPos ∧ 0 < L.sigNeg := by
  rw [L.isIndefinite_iff_not_semidef, L.isPosSemidef_iff_sigNeg_eq_zero,
    L.isNegSemidef_iff_sigPos_eq_zero, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, and_comm]

private lemma unitNorm_split_props {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) (hUni : L.IsUnimodular) (x : L) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hx : L.integralNorm x = s) :
    let W := ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
      (L.isSymm_integralForm.restrict _)
    ∃ _ : Isometry ((rankOne s).orthogonalSum W) L,
      W.IsUnimodular ∧ Module.finrank ℤ W + 1 = Module.finrank ℤ L ∧
      (s = 1 → W.sigPos + 1 = L.sigPos ∧ W.sigNeg = L.sigNeg) ∧
      (s = -1 → W.sigPos = L.sigPos ∧ W.sigNeg + 1 = L.sigNeg) ∧
      ∀ t : L.integralForm.orthogonal (ℤ ∙ x), ¬ Even (L.integralNorm (t : L)) → ¬ W.IsEven := by
  intro W; have hxx : L.integralForm x x = s := by simpa [integralNorm_apply] using hx
  have hx_unit : IsUnit (L.integralForm x x) := by rw [hxx]; rcases hs with rfl | rfl <;> simp
  have heq := ofGramMatrix_singleton_eq_rankOne s hxx
    (by ext; rfl : (Matrix.of fun _ _ : Fin 1 ↦ L.integralForm x x).IsSymm)
  let e := ((Isometry.ofEq heq.symm).orthogonalSum (Isometry.refl W)).trans
    (L.unitNormSplittingIsometry x hx_unit)
  have hW_uni : W.IsUnimodular := by
    have h1 := e.isUnimodular_iff.mpr hUni
    rw [isUnimodular_iff_isUnit_determinant, determinant_orthogonalSum, rankOne_determinant] at h1
    exact (isUnimodular_iff_isUnit_determinant W).mpr (isUnit_of_mul_isUnit_right h1)
  have hW_rank : Module.finrank ℤ W + 1 = Module.finrank ℤ L := by
    have hf := e.finrank_carrier_eq; rw [finrank_orthogonalSum, finrank_rankOne] at hf; omega
  have hsp := e.sigPos_eq; have hsn := e.sigNeg_eq
  rw [sigPos_orthogonalSum] at hsp; rw [sigNeg_orthogonalSum] at hsn
  refine ⟨e, hW_uni, hW_rank, ?_, ?_, ?_⟩
  · rintro rfl; have hsig := rankOne_signature_of_pos (a := 1) one_pos
    simp only [signature, Prod.mk.injEq] at hsig; omega
  · rintro rfl; have hsig := rankOne_signature_of_neg (a := -1) (by omega)
    simp only [signature, Prod.mk.injEq] at hsig; omega
  · intro t ht hWev; apply ht
    obtain ⟨z, hz⟩ := hWev.exists_norm_eq_two_mul (ofIntegralForm.carrierEquiv _ _ t)
    refine (L.even_integralNorm_iff (t : L)).mpr ⟨z, ?_⟩
    rw [← hz, norm_apply, norm_apply, ← integralForm_cast, ← integralForm_cast,
      ofIntegralForm.integralForm_carrierEquiv]; rfl

private noncomputable def negCarrierEquiv {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) : L ≃ₗ[ℤ] ↥(-L) :=
  LinearEquiv.ofEq L.carrier (-L).carrier (neg_carrier L).symm

private lemma integralForm_negCarrierEquiv {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) (x y : L) :
    (-L).integralForm (negCarrierEquiv L x) (negCarrierEquiv L y) = -L.integralForm x y := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, neg_form, LinearMap.neg_apply, Int.cast_neg, integralForm_cast]; rfl

private noncomputable def piHyperbolicCarrierEquiv (r : ℕ) :
    (Fin r → ↥hyperbolicPlane) ≃ₗ[ℤ] ↥(pi fun _ : Fin r ↦ hyperbolicPlane) where
  toFun x := ⟨fun i ↦ (x i : Fin 2 → ℚ), (mem_pi_carrier_iff _ _).mpr fun i ↦ (x i).2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun x i := ⟨(x : Fin r → Fin 2 → ℚ) i, (mem_pi_carrier_iff _ _).mp x.2 i⟩
  left_inv _ := funext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def hyperbolicPiBasis (r : ℕ) :
    Basis (Fin r × Fin 2) ℤ (pi fun _ : Fin r ↦ hyperbolicPlane) :=
  ((Pi.basis fun _ : Fin r ↦ hyperbolicPlaneBasis).map
    (piHyperbolicCarrierEquiv r)).reindex (Equiv.sigmaEquivProd (Fin r) (Fin 2))

private lemma gramMatrix_hyperbolicPiBasis (r : ℕ) (a b : Fin r) (p q : Fin 2) :
    (pi fun _ : Fin r ↦ hyperbolicPlane).gramMatrix (hyperbolicPiBasis r) (a, p) (b, q) =
      if a = b then if p = q then 0 else 1 else 0 := by
  rw [gramMatrix_apply]; apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, pi_form, piForm_apply]
  have hcoord (x : Fin r) (k : Fin 2) (i : Fin r) :
      ((hyperbolicPiBasis r (x, k) : Fin r → Fin 2 → ℚ) i) =
        if x = i then (hyperbolicPlaneBasis k : Fin 2 → ℚ) else 0 := by
    simp only [hyperbolicPiBasis, Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply,
      Basis.map_apply, piHyperbolicCarrierEquiv, LinearEquiv.coe_mk, Pi.basis_apply]
    by_cases hxi : x = i; · subst hxi; simp [Pi.single_eq_same]
    · simp [hxi]
  simp_rw [hcoord]; by_cases hab : a = b
  · subst hab; rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja.symm]) (by simp)]
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M p q)
      TauCeti.IntegralLattice.gramMatrix_hyperbolicPlaneBasis
    rw [gramMatrix_apply] at hij
    simp only [↓reduceIte, ← integralForm_cast, hij]; fin_cases p <;> fin_cases q <;> simp
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      by_cases hai : a = i; · subst hai; simp [Ne.symm hab]
      · simp [hai]]
    simp [hab]

/-- **Metabolic / hyperbolic-sum theorem**: for any even unimodular lattice `L` of rank `r`,
`L ⊕ (-L)` is isometric to the orthogonal sum of `r` copies of the hyperbolic plane `H`. -/
theorem evenUnimodular_orthogonalSum_neg_iso_hyperbolicPi {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hEven : L.IsEven) (hUni : L.IsUnimodular) :
    Nonempty (Isometry (L.orthogonalSum (-L))
      (pi fun _ : Fin (Module.finrank ℤ L) ↦ hyperbolicPlane)) := by
  classical
  have : L.IsNondegenerate := ⟨hUni.nondegenerate⟩
  let r := Module.finrank ℤ L; let M := L.orthogonalSum (-L)
  let e : Basis (Fin r) ℤ L := Module.finBasis ℤ L; let pairEquiv := L.integralPairingEquiv hUni
  let f : Fin r → L := fun i ↦ pairEquiv.symm (e.dualBasis i)
  have hf_span : Submodule.span ℤ (Set.range f) = ⊤ := (e.dualBasis.map pairEquiv.symm).span_eq
  have he_f (i j : Fin r) : L.integralForm (e i) (f j) = if i = j then 1 else 0 := by
    rw [L.isSymm_integralForm.eq, show L.integralForm (f j) (e i) = (pairEquiv (f j)) (e i) from
      by rw [← L.integralPairingEquiv_toLinearMap hUni]; rfl,
      LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self, eq_comm]
  have hm : ∀ i : Fin r, ∃ m : ℤ, L.integralForm (f i) (f i) = 2 * m := fun i ↦ by
    obtain ⟨k, hk⟩ := hEven.exists_norm_eq_two_mul (f i)
    exact ⟨k, Int.cast_injective (α := ℚ) (by
      rw [L.integralForm_cast, ← L.norm_apply, hk]; push_cast; ring)⟩
  choose m hm_eq using hm
  let inl := orthogonalSumInl L (-L); let inr := orthogonalSumInr L (-L)
  let u : Fin r → M := fun i ↦ inl (e i) + inr (negCarrierEquiv L (e i))
  let v₀ : Fin r → M := fun i ↦ inl (f i)
  let v : Fin r → M := fun i ↦
    v₀ i - m i • u i - ∑ j ∈ Finset.univ.filter (· < i), (L.integralForm (f i) (f j)) • u j
  have huu (i j : Fin r) : M.integralForm (u i) (u j) = 0 := by
    simp only [M, u, inl, inr, integralForm_orthogonalSum, map_add, LinearMap.add_apply,
      orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl, orthogonalSumSnd_inr,
      map_zero, LinearMap.zero_apply, add_zero, zero_add, integralForm_negCarrierEquiv]; ring
  have huv₀ (i j : Fin r) : M.integralForm (u i) (v₀ j) = if i = j then 1 else 0 := by
    simp only [M, u, v₀, inl, inr, integralForm_orthogonalSum, map_add, LinearMap.add_apply,
      orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl, orthogonalSumSnd_inr,
      map_zero, LinearMap.zero_apply, add_zero, he_f]
  have huv (i j : Fin r) : M.integralForm (u i) (v j) = if i = j then 1 else 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, map_sum, huu, mul_zero,
      Finset.sum_const_zero, sub_zero, huv₀]
  have hvu (i j : Fin r) : M.integralForm (v i) (u j) = if i = j then 1 else 0 := by
    rw [M.isSymm_integralForm.eq, huv]; simp only [eq_comm]
  have hvv₀ (i j : Fin r) : M.integralForm (v₀ i) (v₀ j) = L.integralForm (f i) (f j) := by
    simp [M, v₀, inl, integralForm_orthogonalSum]
  have hvv_le {i j : Fin r} (hji : j ≤ i) : M.integralForm (v i) (v j) = 0 := by
    have h1 : M.integralForm (v i) (v j) =
        M.integralForm (v i) (v₀ j) - m j * M.integralForm (v i) (u j) := by
      rw [show v j = v₀ j - m j • u j -
          ∑ k ∈ Finset.univ.filter (· < j), (L.integralForm (f j) (f k)) • u k from rfl]
      simp only [map_sub, map_smul, smul_eq_mul, map_sum]
      rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [hvu, (lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hji).ne'], sub_zero]
    have h2 : M.integralForm (v i) (v₀ j) = L.integralForm (f i) (f j) -
        m i * (if i = j then 1 else 0) - ∑ k ∈ Finset.univ.filter (· < i),
          (L.integralForm (f i) (f k)) * (if k = j then 1 else 0) := by
      simp only [v, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        map_sum, LinearMap.sum_apply, hvv₀, huv₀]
    rw [h1, h2, hvu]
    rcases eq_or_lt_of_le hji with rfl | hjlt
    · rw [Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2.ne], hm_eq]
      simp; ring
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) fun hmem ↦
        False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩))]; simp [hjlt.ne']
  have hvv (i j : Fin r) : M.integralForm (v i) (v j) = 0 :=
    (le_total j i).elim hvv_le fun hij ↦ M.isSymm_integralForm.eq (v i) (v j) ▸ hvv_le hij
  let vec : Fin r × Fin 2 → M := fun p ↦ if p.2 = 0 then u p.1 else v p.1
  have hvec_li : LinearIndependent ℤ vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨j, k⟩
    have hpair (z : M) (hz : ∀ p, M.integralForm (vec p) z = if p = (j, k) then 1 else 0) :
        c (j, k) = 0 := by
      simpa [hz] using congrArg (M.integralForm · z) hc
    fin_cases k
    · exact hpair (v j) fun ⟨a, b⟩ ↦ by fin_cases b <;> simp [vec, huv, hvv, Prod.ext_iff]
    · exact hpair (u j) fun ⟨a, b⟩ ↦ by fin_cases b <;> simp [vec, huu, hvu, Prod.ext_iff]
  have hvec_span : ⊤ ≤ Submodule.span ℤ (Set.range vec) := by
    intro p _
    have hu_m (i : Fin r) : u i ∈ Submodule.span ℤ (Set.range vec) :=
      Submodule.subset_span ⟨(i, 0), by simp [vec]⟩
    have hv₀_m (i : Fin r) : v₀ i ∈ Submodule.span ℤ (Set.range vec) := by
      rw [show v₀ i = v i + m i • u i + ∑ j ∈ Finset.univ.filter (· < i),
        (L.integralForm (f i) (f j)) • u j by simp only [v]; abel]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(i, 1), by simp [vec]⟩)
        (Submodule.smul_mem _ _ (hu_m i)))
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hu_m j))
    let z : L := (negCarrierEquiv L).symm (orthogonalSumSnd L (-L) p)
    have hdecomp : p =
        inl (orthogonalSumFst L (-L) p - z) + (inl z + inr (negCarrierEquiv L z)) := by
      conv_lhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq L (-L) p]
      rw [← LinearEquiv.apply_symm_apply (negCarrierEquiv L) (orthogonalSumSnd L (-L) p),
        map_sub]; abel
    rw [hdecomp]
    have hmem (g : L →ₗ[ℤ] M) (w : Fin r → L) (hw_sp : Submodule.span ℤ (Set.range w) = ⊤)
        (hg : ∀ i, g (w i) ∈ Submodule.span ℤ (Set.range vec)) (x : L) :
        g x ∈ Submodule.span ℤ (Set.range vec) := by
      have hx : x ∈ Submodule.span ℤ (Set.range w) := hw_sp ▸ trivial
      induction hx using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact hg i
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    refine Submodule.add_mem _ (hmem inl f hf_span hv₀_m _)
      (hmem (inl + inr.comp (negCarrierEquiv L).toLinearMap) e e.span_eq hu_m z)
  have hgram : M.gramMatrix (Basis.mk hvec_li hvec_span) =
      (pi fun _ : Fin r ↦ hyperbolicPlane).gramMatrix (hyperbolicPiBasis r) := by
    ext ⟨a, p⟩ ⟨b, q⟩; rw [gramMatrix_hyperbolicPiBasis, gramMatrix_apply]
    simp only [Basis.coe_mk, vec]; fin_cases p <;> fin_cases q <;> simp [huu, huv, hvu, hvv]
  exact ⟨Isometry.ofGramMatrixEq (Basis.mk hvec_li hvec_span) (hyperbolicPiBasis r) hgram⟩

/-- **`E₈ ⊕ (-E₈) ≅ 8H`**: the orthogonal sum of `E₈` and `-E₈` is isometric to eight copies of
the hyperbolic plane. -/
theorem e8PlusNegE8_iso_eightHyperbolicPlanes :
    Nonempty (Isometry (typeE₈RootLattice.orthogonalSum (-typeE₈RootLattice))
      (pi fun _ : Fin 8 ↦ hyperbolicPlane)) := by
  obtain ⟨e₁⟩ := evenUnimodular_orthogonalSum_neg_iso_hyperbolicPi
    isEven_typeE₈RootLattice isUnimodular_typeE₈RootLattice
  exact ⟨e₁.trans (Isometry.piCongrLeft (fun _ : Fin 8 ↦ hyperbolicPlane)
    (finCongr (by rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun])))⟩

private lemma unitLattice_eq_pi_rankOne_one (n : ℕ) :
    unitLattice (Fin n) = pi fun _ : Fin n ↦ rankOne 1 :=
  TauCeti.IntegralLattice.ext
    (Submodule.ext fun _ ↦ by simp [mem_unitLattice_carrier_iff, mem_rankOne_carrier_iff])
    (LinearMap.ext₂ fun _ _ ↦ by
      simp [unitLattice_form_apply, pi_form, piForm_apply, rankOne_form_apply])

private lemma neg_unitLattice_eq_pi_rankOne_neg_one (n : ℕ) :
    -unitLattice (Fin n) = pi fun _ : Fin n ↦ rankOne (-1) :=
  TauCeti.IntegralLattice.ext
    (Submodule.ext fun _ ↦ by
      simp [neg_carrier, mem_unitLattice_carrier_iff, mem_rankOne_carrier_iff])
    (LinearMap.ext₂ fun _ _ ↦ by
      simp [neg_form, unitLattice_form_apply, pi_form, piForm_apply, rankOne_form_apply])

private lemma isEven_ofIntegralForm_orthogonal {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) {w : L} (hw : L.IsCharacteristicVector w) :
    (ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ w)))
      (L.isSymm_integralForm.restrict _)).IsEven := by
  rw [isEven_iff_forall_norm]; intro y
  obtain ⟨t, rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective y
  have hcongr := (L.isCharacteristicVector_iff w).mp hw (t : L)
  rw [t.2 w (Submodule.mem_span_singleton_self w)] at hcongr
  obtain ⟨z, hz⟩ := (L.even_integralNorm_iff (t : L)).mp
    (even_iff_two_dvd.mpr (Int.modEq_zero_iff_dvd.mp hcongr.symm))
  refine ⟨z, ?_⟩
  simpa [norm_apply, ← integralForm_cast, ofIntegralForm.integralForm_carrierEquiv] using hz

private lemma isUnimodular_pi_rankOne_neg_one (n : ℕ) :
    (pi fun _ : Fin n ↦ rankOne (-1)).IsUnimodular := by
  rw [← neg_unitLattice_eq_pi_rankOne_neg_one n]
  exact isUnimodular_neg ((isUnimodular_iff_isUnit_determinant _).mpr
    (by rw [unitLattice_determinant]; exact isUnit_one))

private lemma signature_pi_rankOne_neg_one (n : ℕ) :
    (pi fun _ : Fin n ↦ rankOne (-1)).signature = (0, 0, n) := by
  have hs := unitLattice_signature (Fin n)
  simp only [signature, Prod.mk.injEq, Fintype.card_fin] at hs
  rw [← neg_unitLattice_eq_pi_rankOne_neg_one n, signature_neg, hs.2.2, hs.2.1, hs.1]

/-- **Four-manifold stabilization identity**: `⟨1⟩ ⊕ (-E₈)` is isometric to `⟨1⟩ ⊕ 8⟨-1⟩`. -/
theorem rankOne_one_orthogonalSum_negE8_iso :
    Nonempty (Isometry ((rankOne 1).orthogonalSum (-typeE₈RootLattice))
      ((rankOne 1).orthogonalSum (pi fun _ : Fin 8 ↦ rankOne (-1)))) := by
  let N := pi fun _ : Fin 8 ↦ rankOne (-1); let M := (rankOne 1).orthogonalSum N
  let w : M := orthogonalSumInl (rankOne 1) N ⟨3, (mem_rankOne_carrier_iff 1 3).mpr ⟨3,
    by norm_num⟩⟩ + orthogonalSumInr (rankOne 1) N ⟨fun _ ↦ 1,
    (mem_pi_carrier_iff _ _).mpr fun _ ↦ (mem_rankOne_carrier_iff (-1) 1).mpr ⟨1, by norm_num⟩⟩
  have hw_norm : M.integralNorm w = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [integralNorm_cast, norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply,
      show (w.1.1 : ℚ) = 3 by simp [w], show (w.1.2 : Fin 8 → ℚ) = fun _ ↦ 1 by simp [w],
      rankOne_form_apply, pi_form, piForm_apply]
    simp only [rankOne_form_apply]; norm_num
  have hw_char : M.IsCharacteristicVector w := by
    rw [TauCeti.IntegralLattice.isCharacteristicVector_orthogonalSum_iff]
    refine ⟨(isCharacteristicVector_rankOne_one_iff _).mpr ⟨3, by decide, by simp [w]⟩, ?_⟩
    rw [TauCeti.IntegralLattice.isCharacteristicVector_iff]; intro x; rw [Int.modEq_iff_dvd]
    have hsnd : (orthogonalSumSnd (rankOne 1) N w : Fin 8 → ℚ) = fun _ ↦ 1 := by simp [w]
    choose k hk using fun i : Fin 8 ↦
      (mem_rankOne_carrier_iff (-1) _).mp ((mem_pi_carrier_iff _ _).mp x.2 i)
    have hform : N.integralForm (orthogonalSumSnd (rankOne 1) N w) x = -∑ i : Fin 8, k i := by
      apply Int.cast_injective (α := ℚ)
      rw [integralForm_cast, pi_form, piForm_apply, hsnd, Int.cast_neg, Int.cast_sum]
      simp [rankOne_form_apply, ← hk, Finset.sum_neg_distrib]
    have hnorm : N.integralNorm x = -∑ i : Fin 8, k i ^ 2 := by
      apply Int.cast_injective (α := ℚ)
      rw [integralNorm_cast, norm_apply, pi_form, piForm_apply, Int.cast_neg, Int.cast_sum]
      simp [rankOne_form_apply, ← hk, Finset.sum_neg_distrib, sq]
    rw [hform, hnorm, show (-∑ i : Fin 8, k i ^ 2) - (-∑ i : Fin 8, k i) =
      ∑ i : Fin 8, (k i - k i ^ 2) by rw [Finset.sum_sub_distrib]; ring]
    exact Finset.dvd_sum fun i _ ↦ (Int.even_sub.mpr (by simp [sq, Int.even_mul])).two_dvd
  have hM_uni : M.IsUnimodular := (isUnimodular_iff_isUnit_determinant M).mpr <| by
    rw [determinant_orthogonalSum, rankOne_determinant, one_mul]
    exact (isUnimodular_iff_isUnit_determinant N).mp (isUnimodular_pi_rankOne_neg_one 8)
  obtain ⟨e_split, hW_uni, _, hW_sig, _, _⟩ :=
    unitNorm_split_props M hM_uni w 1 (Or.inl rfl) hw_norm
  obtain ⟨hWp, hWn⟩ := hW_sig rfl
  have h1s := rankOne_signature_of_pos (a := 1) one_pos; have hNs := signature_pi_rankOne_neg_one 8
  simp only [signature, Prod.mk.injEq] at h1s hNs
  have hMp : M.sigPos = 1 := by rw [sigPos_orthogonalSum, h1s.1, hNs.1]
  have hMn : M.sigNeg = 8 := by rw [sigNeg_orthogonalSum, h1s.2.2, hNs.2.2]
  set W := ofIntegralForm (M.integralForm.restrict (M.integralForm.orthogonal (ℤ ∙ w)))
    (M.isSymm_integralForm.restrict _)
  have hW_sigPos : W.sigPos = 0 := by omega
  have hW_rank : Module.finrank ℤ W = 8 := by
    rw [isUnimodular_finrank_eq_sigPos_add_sigNeg hW_uni, hW_sigPos]; omega
  obtain ⟨eE8⟩ := IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven
    ((isPosDef_neg_iff W).mpr ((W.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero).mpr
      ⟨hW_sigPos, isUnimodular_sigNull_eq_zero hW_uni⟩))
    (isUnimodular_neg hW_uni) ((isEven_neg_iff W).mpr (isEven_ofIntegralForm_orthogonal M hw_char))
    (by rw [finrank_neg, hW_rank])
  have eSmul := eE8.smul (-1); rw [← neg_def, ← neg_def, neg_neg] at eSmul
  exact ⟨((Isometry.refl (rankOne 1)).orthogonalSum eSmul).trans e_split⟩

private def mkIso {V : Type u} [AddCommGroup V] [Module ℚ V] {W : Type v} [AddCommGroup W]
    [Module ℚ W] {L : TauCeti.IntegralLattice V} {M : TauCeti.IntegralLattice W}
    (f : V ≃ₗ[ℚ] W) (hf : ∀ x y : V, M.form (f x) (f y) = L.form x y)
    (hc : Submodule.map (f.toLinearMap.restrictScalars ℤ) L.carrier = M.carrier) : Isometry L M :=
  { toLinearEquiv := f, map_app' := hf, map_carrier := hc }

/-- **Hyperbolic-plus-`⟨1⟩` splitting**: `H ⊕ ⟨1⟩ ≅ ⟨1⟩ ⊕ ⟨1⟩ ⊕ ⟨-1⟩`. -/
theorem hyperbolicPlane_orthogonalSum_rankOne_one_iso :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (rankOne 1))
      (((rankOne 1).orthogonalSum (rankOne 1)).orthogonalSum (rankOne (-1)))) := by
  let f : ((Fin 2 → ℚ) × ℚ) ≃ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
    { toFun x := ((x.1 1 + x.2, x.1 0 - x.2), -x.1 0 + x.1 1 + x.2)
      map_add' _ _ := by ext <;> dsimp <;> ring
      map_smul' _ _ := by ext <;> dsimp <;> ring
      invFun y := (![y.1.1 - y.2, y.1.2 + y.2], y.1.1 - y.1.2 - y.2)
      left_inv x := Prod.ext (by ext i; fin_cases i <;> simp) (by ring)
      right_inv y := by ext <;> dsimp <;> ring }
  refine ⟨mkIso f (fun x y ↦ by
    simp only [f, orthogonalSum_form, LinearMap.BilinForm.prod_apply, hyperbolicPlane_form_apply,
      rankOne_form_apply]; dsimp; ring) ?_⟩
  ext ⟨⟨u, v⟩, w⟩; simp only [Submodule.mem_map, orthogonalSum_carrier, Submodule.mem_prod,
    mem_hyperbolicPlane_carrier_iff, mem_rankOne_carrier_iff]
  constructor
  · rintro ⟨⟨p, c⟩, ⟨hp, ⟨kc, rfl⟩⟩, h⟩
    obtain ⟨ka, ha⟩ := hp 0; obtain ⟨kb, hb⟩ := hp 1
    have h' := Prod.mk.inj h; have h'' := Prod.mk.inj h'.1
    refine ⟨⟨⟨kb + kc, ?_⟩, ⟨ka - kc, ?_⟩⟩, ⟨-ka + kb + kc, ?_⟩⟩ <;>
      [dsimp [f] at h''; dsimp [f] at h''; dsimp [f] at h'] <;> push_cast <;> linarith
  · rintro ⟨⟨⟨ku, rfl⟩, ⟨kv, rfl⟩⟩, ⟨kw, rfl⟩⟩
    refine ⟨f.symm (((ku : ℚ), (kv : ℚ)), (kw : ℚ)), ⟨fun i ↦ ?_, ⟨ku - kv - kw, ?_⟩⟩,
      f.apply_symm_apply _⟩
    · fin_cases i <;> [exact ⟨ku - kw, by simp [f]⟩; exact ⟨kv + kw, by simp [f]⟩]
    · simp [f]

private noncomputable def negHyperbolicPlaneIso : Isometry (-hyperbolicPlane) hyperbolicPlane := by
  let f : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun x := ![x 0, -x 1]
      map_add' _ _ := by ext i; fin_cases i <;> [simp; (dsimp; ring)]
      map_smul' _ _ := by ext i; fin_cases i <;> simp
      invFun x := ![x 0, -x 1]
      left_inv _ := by ext i; fin_cases i <;> simp
      right_inv _ := by ext i; fin_cases i <;> simp }
  refine mkIso f (fun x y ↦ by simp [f, neg_form, hyperbolicPlane_form_apply]; ring) ?_
  ext x; simp only [Submodule.mem_map, neg_carrier, mem_hyperbolicPlane_carrier_iff]
  have hmem (v : Fin 2 → ℚ) (hv : ∀ i, ∃ z : ℤ, (z : ℚ) = v i) :
      ∀ i, ∃ z : ℤ, (z : ℚ) = (f v) i := fun i ↦ by
    fin_cases i <;> [exact hv 0; (obtain ⟨z, hz⟩ := hv 1; exact ⟨-z, by simp [f, hz]⟩)]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ hr ▸ hmem y hy, fun hx ↦ ⟨f x, hmem x hx, f.apply_symm_apply x⟩⟩

private lemma neg_orthogonalSum_eq {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W : Type v} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice V) (M : TauCeti.IntegralLattice W) :
    -(L.orthogonalSum M) = (-L).orthogonalSum (-M) :=
  TauCeti.IntegralLattice.ext (Submodule.ext fun _ ↦ by simp [neg_carrier, orthogonalSum_carrier])
    (LinearMap.ext₂ fun _ _ ↦ by simp [neg_form, orthogonalSum_form]; abel)

/-- **Hyperbolic-plus-`⟨-1⟩` splitting**: `H ⊕ ⟨-1⟩ ≅ ⟨-1⟩ ⊕ ⟨-1⟩ ⊕ ⟨1⟩`. -/
theorem hyperbolicPlane_orthogonalSum_rankOne_neg_one_iso :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (rankOne (-1)))
      (((rankOne (-1)).orthogonalSum (rankOne (-1))).orthogonalSum (rankOne 1))) := by
  obtain ⟨e⟩ := hyperbolicPlane_orthogonalSum_rankOne_one_iso; have eNeg := e.smul (-1)
  rw [← neg_def, ← neg_def] at eNeg; simp only [neg_orthogonalSum_eq] at eNeg
  have hm1 : rankOne (-1) = -rankOne 1 := by simpa using rankOne_eq_neg_rankOne_neg (-1)
  have h1 : rankOne 1 = -rankOne (-1) := rankOne_eq_neg_rankOne_neg 1
  exact ⟨((negHyperbolicPlaneIso.symm.orthogonalSum (Isometry.ofEq hm1)).trans eNeg).trans
    (((Isometry.ofEq hm1.symm).orthogonalSum (Isometry.ofEq hm1.symm)).orthogonalSum
      (Isometry.ofEq h1.symm))⟩

/-! ## Part 3: Classification of Indefinite Odd Unimodular Lattices -/

private lemma rankOne_orthogonalSum_pi_iso (a : ℤ) (n : ℕ) :
    Nonempty (Isometry ((rankOne a).orthogonalSum (pi fun _ : Fin n ↦ rankOne a))
      (pi fun _ : Fin (n + 1) ↦ rankOne a)) := by
  let f : (ℚ × (Fin n → ℚ)) ≃ₗ[ℚ] (Fin (n + 1) → ℚ) :=
    { toFun p := Fin.cons p.1 p.2
      map_add' _ _ := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' _ _ := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      invFun w := (w 0, Fin.tail w)
      left_inv p := Prod.ext rfl (by ext i; simp)
      right_inv w := Fin.cons_self_tail w }
  refine ⟨mkIso f (fun x y ↦ by
    simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply, pi_form, piForm_apply,
      Fin.sum_univ_succ]; rfl) ?_⟩
  ext w; simp only [Submodule.mem_map, orthogonalSum_carrier, Submodule.mem_prod,
    mem_pi_carrier_iff, f]
  exact ⟨fun ⟨p, ⟨h1, h2⟩, hrw⟩ i ↦ hrw ▸ Fin.cases h1 h2 i,
    fun hw ↦ ⟨(w 0, Fin.tail w), ⟨hw 0, fun j ↦ hw j.succ⟩, Fin.cons_self_tail w⟩⟩

private lemma pi_rankOne_one_iso (a : ℤ) :
    Nonempty (Isometry (rankOne a) (pi fun _ : Fin 1 ↦ rankOne a)) :=
  ⟨(Isometry.piUnique (fun _ : Fin 1 ↦ rankOne a)).symm⟩

private lemma diagonal_extend_pos {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {x : L}
    {W : TauCeti.IntegralLattice (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (ℤ ∙ x)))}
    (eSplit : Isometry ((rankOne 1).orthogonalSum W) L) {p' q' : ℕ}
    (eW : Isometry W ((pi fun _ : Fin p' ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin q' ↦ rankOne (-1))))
    (hp : p' + 1 = L.sigPos) (hq : q' = L.sigNeg) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨eCons⟩ := rankOne_orthogonalSum_pi_iso 1 p'
  exact ⟨((eSplit.symm.trans ((Isometry.refl _).orthogonalSum eW)).trans
    (Isometry.orthogonalSumAssoc (rankOne 1) _ _).symm).trans
    ((eCons.trans (Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
      (finCongr hp))).orthogonalSum
      (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1)) (finCongr hq)))⟩

private lemma diagonal_extend_neg {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {x : L}
    {W : TauCeti.IntegralLattice (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (ℤ ∙ x)))}
    (eSplit : Isometry ((rankOne (-1)).orthogonalSum W) L) {p' q' : ℕ}
    (eW : Isometry W ((pi fun _ : Fin p' ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin q' ↦ rankOne (-1))))
    (hp : p' = L.sigPos) (hq : q' + 1 = L.sigNeg) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨eCons⟩ := rankOne_orthogonalSum_pi_iso (-1) q'
  let e1 := ((eSplit.symm.trans ((Isometry.refl _).orthogonalSum eW)).trans
    (Isometry.orthogonalSumAssoc (rankOne (-1)) _ _).symm).trans
    (((Isometry.orthogonalSumComm (rankOne (-1)) _).orthogonalSum (Isometry.refl _)).trans
      (Isometry.orthogonalSumAssoc _ (rankOne (-1)) _))
  exact ⟨e1.trans ((Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
    (finCongr hp)).orthogonalSum
    (eCons.trans (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1)) (finCongr hq))))⟩

private lemma exists_primitive_smul_eq {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) {x : L} (hx : x ≠ 0) :
    ∃ (g : ℕ) (y : L), 0 < g ∧ (g : ℤ) • y = x ∧
      y ≠ 0 ∧ ∀ (d : ℤ) (z : L), d • z = y → IsUnit d := by
  let b := Module.finBasis ℤ L; let c := fun i ↦ b.repr x i
  let g : ℕ := Finset.univ.gcd fun i ↦ (c i).natAbs
  have hg_pos : 0 < g := by
    by_contra hg0; have h0 : g = 0 := by omega
    rw [Finset.gcd_eq_zero_iff] at h0; apply hx; rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [c, Int.natAbs_eq_zero.mp (h0 i hi)]
  have hdvd (i) : (g : ℤ) ∣ c i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let y : L := ∑ i, (c i / (g : ℤ)) • b i
  have hgy : (g : ℤ) • y = x := by
    apply b.repr.injective; ext i
    simp [y, c, map_sum, Finsupp.single_apply, Int.mul_ediv_cancel' (hdvd i)]
  refine ⟨g, y, hg_pos, hgy, fun hy0 ↦ hx (by simp [← hgy, hy0]), fun d z hdz ↦ ?_⟩
  have hcoord (i) : d * b.repr z i = c i / (g : ℤ) := by
    have h1 := congrArg (fun m ↦ b.repr m i) hdz
    rw [LinearMapClass.map_smul_of_tower, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1.trans (by simp [y, map_sum, Finsupp.single_apply])
  have hgdvd : g * d.natAbs ∣ g := Finset.dvd_gcd fun i _ ↦ by
    have hi := congrArg Int.natAbs (by rw [hcoord i, Int.mul_ediv_cancel' (hdvd i)] :
      (g : ℤ) * (d * b.repr z i) = c i)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hi
    exact ⟨(b.repr z i).natAbs, by rw [← hi]; ring⟩
  rcases hgdvd with ⟨k, hk⟩
  exact Int.isUnit_iff_natAbs_eq.mpr
    (Nat.dvd_one.mp ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_one]; linarith)⟩)

private lemma exists_integralForm_eq_one_of_primitive {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) {u : L}
    (hprim : ∀ (d : ℤ) (y : L), d • y = u → IsUnit d) : ∃ v : L, L.integralForm u v = 1 := by
  have : L.IsNondegenerate := ⟨hUni.nondegenerate⟩
  let I : Ideal ℤ := LinearMap.range (L.integralForm u)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hspan : Ideal.span {d} = I := Submodule.IsPrincipal.span_singleton_generator I
  obtain ⟨v₀, hv₀⟩ := (hspan ▸ Ideal.subset_span rfl : d ∈ I)
  have hdvd (w : L) : d ∣ L.integralForm u w := Ideal.mem_span_singleton.mp (hspan.symm ▸ ⟨w, rfl⟩)
  let φ : Module.Dual ℤ L :=
    { toFun w := L.integralForm u w / d
      map_add' x y := by rw [map_add, Int.add_ediv_of_dvd_left (hdvd x)]
      map_smul' c x := by simp [Int.mul_ediv_assoc c (hdvd x)] }
  let y : L := (L.integralPairingEquiv hUni).symm φ
  have hdy : d • y = u := ((L.isUnimodular_iff_integralForm_bijective).mp hUni).1 <| by
    ext w; have hy : L.integralForm y w = φ w := by
      have h1 : L.integralForm y w = (L.integralPairingEquiv hUni y) w := by
        rw [← L.integralPairingEquiv_toLinearMap hUni]; rfl
      rw [h1, LinearEquiv.apply_symm_apply]
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hy]
    exact Int.mul_ediv_cancel' (hdvd w)
  rcases Int.isUnit_iff.mp (hprim d y hdy) with hd1 | hd1
  · exact ⟨v₀, by rw [← hd1]; exact hv₀⟩
  · exact ⟨-v₀, by rw [map_neg, hv₀, hd1, neg_neg]⟩

private lemma exists_unitNorm_oddOrth_of_primitive_isotropic {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) (hOdd : ¬ L.IsEven)
    {u : L} (hiso : L.integralNorm u = 0) (hprim : ∀ (d : ℤ) (y : L), d • y = u → IsUnit d) :
    ∃ x y : L, L.integralNorm x = 1 ∧ L.integralNorm y = -1 ∧
      L.integralForm x (u - x) = 0 ∧ ¬ Even (L.integralNorm (u - x)) ∧
      L.integralForm y (u + y) = 0 ∧ ¬ Even (L.integralNorm (u + y)) := by
  obtain ⟨v, huv⟩ := exists_integralForm_eq_one_of_primitive hUni hprim
  have hvu : L.integralForm v u = 1 := (L.isSymm_integralForm.eq v u).trans huv
  have huu : L.integralForm u u = 0 := by simpa [integralNorm_apply] using hiso
  have finish : ∀ (x y : L), L.integralNorm x = 1 → L.integralNorm y = -1 →
      L.integralForm u x = 1 → L.integralForm u y = 1 →
      ∃ x' y' : L, L.integralNorm x' = 1 ∧ L.integralNorm y' = -1 ∧
        L.integralForm x' (u - x') = 0 ∧ ¬ Even (L.integralNorm (u - x')) ∧
        L.integralForm y' (u + y') = 0 ∧ ¬ Even (L.integralNorm (u + y')) :=
    fun x y hxx hyy hux huy ↦ ⟨x, y, hxx, hyy,
      by rw [map_sub, L.isSymm_integralForm.eq x u, hux, ← integralNorm_apply, hxx]; norm_num,
      by rw [integralNorm_sub, hiso, hux, hxx]; norm_num,
      by rw [map_add, L.isSymm_integralForm.eq y u, huy, ← integralNorm_apply, hyy]; norm_num,
      by rw [integralNorm_add, hiso, huy, hyy]; norm_num⟩
  by_cases hv : Even (L.integralNorm v)
  · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hv
    let v₀ : L := v - m • u
    have hv₀u : L.integralForm v₀ u = 1 := by simp [v₀, hvu, huu]
    have huv₀ : L.integralForm u v₀ = 1 := (L.isSymm_integralForm.eq u v₀).trans hv₀u
    have hv₀_0 : L.integralForm v₀ v₀ = 0 := by
      rw [← integralNorm_apply]
      simp only [v₀, integralNorm_sub, integralNorm_zsmul, map_smul, smul_eq_mul, hiso, hm, hvu]
      ring
    obtain ⟨z, hz⟩ : ∃ z : L, ¬ Even (L.integralNorm z) := by
      by_contra h; push Not at h
      exact hOdd ((L.isEven_iff_forall_norm).mpr fun z ↦ (L.even_integralNorm_iff z).mp (h z))
    let a := L.integralForm v₀ z; let b := L.integralForm u z; let w : L := z - a • u - b • v₀
    have huw : L.integralForm u w = 0 := by simp [w, a, b, huu, huv₀]
    have hv₀w : L.integralForm v₀ w = 0 := by simp [w, a, b, hv₀u, hv₀_0]
    have hw_odd : ¬ Even (L.integralNorm w) := by
      have hnw : L.integralNorm w = L.integralNorm z - 2 * a * b := by
        rw [integralNorm_apply]; simp only [w, a, b, map_sub, LinearMap.sub_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, huu, hv₀u, huv₀, hv₀_0]
        rw [L.isSymm_integralForm.eq u z, L.isSymm_integralForm.eq v₀ z, ← integralNorm_apply]; ring
      intro hev; apply hz
      rw [show L.integralNorm z = L.integralNorm w + 2 * (a * b) by linarith]
      exact hev.add (even_two_mul _)
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hw_odd
    have hww : L.integralForm w w = 2 * k + 1 := by simpa [integralNorm_apply] using hk
    have hwu : L.integralForm w u = 0 := (L.isSymm_integralForm.eq w u).trans huw
    have hwv₀ : L.integralForm w v₀ = 0 := (L.isSymm_integralForm.eq w v₀).trans hv₀w
    have hlin (c : ℤ) : L.integralNorm (c • u + v₀ + w) = 2 * c + (2 * k + 1) := by
      rw [integralNorm_apply]; simp only [map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, huu, huv₀, huw, hv₀u, hv₀_0, hv₀w, hwu, hwv₀, hww]; ring
    exact finish ((-k) • u + v₀ + w) ((-k - 1) • u + v₀ + w) (by rw [hlin]; ring)
      (by rw [hlin]; ring) (by simp [huu, huv₀, huw]) (by simp [huu, huv₀, huw])
  · obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hv
    refine finish (v - m • u) (v - (m + 1) • u) ?_ ?_ (by simp [huv, huu]) (by simp [huv, huu])
    · simp only [integralNorm_sub, integralNorm_zsmul, map_smul, smul_eq_mul, hiso, hm, hvu]; ring
    · simp only [integralNorm_sub, integralNorm_zsmul, map_smul, smul_eq_mul, hiso, hm, hvu]; ring

private lemma indefiniteOddUnimodular_of_primitive_isotropic {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) (hIndef : L.IsIndefinite)
    (hOdd : ¬ L.IsEven) (hIso : ∃ u : L, u ≠ 0 ∧ L.integralNorm u = 0)
    (ih : ∀ {V' : Type u} [AddCommGroup V'] [Module ℚ V'] (M : TauCeti.IntegralLattice V'),
      Module.finrank ℤ M < Module.finrank ℤ L → M.IsUnimodular → M.IsIndefinite → ¬ M.IsEven →
      Nonempty (Isometry M ((pi fun _ : Fin M.sigPos ↦ rankOne 1).orthogonalSum
        (pi fun _ : Fin M.sigNeg ↦ rankOne (-1))))) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨u₀, hu₀_ne, hu₀_iso⟩ := hIso
  obtain ⟨g, u, hg_pos, hgu, _, hu_prim⟩ := exists_primitive_smul_eq L hu₀_ne
  have hu_iso : L.integralNorm u = 0 := by
    have h2 := congrArg L.integralNorm hgu; rw [integralNorm_zsmul, hu₀_iso] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg_pos.ne'))
  obtain ⟨x, y, hx, hy, hxx', hx'odd, hyy', hy'odd⟩ :=
    exists_unitNorm_oddOrth_of_primitive_isotropic hUni hOdd hu_iso hu_prim
  obtain ⟨hsp, hsn⟩ := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos L).mp hIndef
  have hrank := isUnimodular_finrank_eq_sigPos_add_sigNeg hUni
  rcases eq_or_lt_of_le (by omega : 2 ≤ Module.finrank ℤ L) with hr2 | _
  · have hp : L.sigPos = 1 := by omega
    have hq : L.sigNeg = 1 := by omega
    obtain ⟨eSplit, _, hW_rank, _, _, _⟩ := unitNorm_split_props L hUni x 1 (Or.inl rfl) hx
    have hdetL : L.determinant = -1 := by
      rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hq,
        (L.isUnimodular_iff_discriminant_eq_one).mp hUni]; norm_num
    set W := ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
      (L.isSymm_integralForm.restrict _)
    have hdetW : W.determinant = -1 := by
      have he := eSplit.determinant_eq
      rw [determinant_orthogonalSum, rankOne_determinant, one_mul, hdetL] at he; exact he
    have hW_r1 : Module.finrank ℤ W = 1 := by omega
    obtain ⟨eW_m1⟩ := nonempty_isometry_of_finrank_le_one (M := rankOne (-1))
      (by rw [hW_r1, finrank_rankOne]) (by omega) (by rw [hdetW, rankOne_determinant])
    obtain ⟨e1⟩ := pi_rankOne_one_iso 1; obtain ⟨em1⟩ := pi_rankOne_one_iso (-1)
    exact ⟨eSplit.symm.trans ((e1.trans (Isometry.piCongrLeft
      (fun _ : Fin L.sigPos ↦ rankOne 1) (finCongr hp.symm))).orthogonalSum
      (eW_m1.trans (em1.trans (Isometry.piCongrLeft
        (fun _ : Fin L.sigNeg ↦ rankOne (-1)) (finCongr hq.symm)))))⟩
  · by_cases hsp2 : 2 ≤ L.sigPos
    · obtain ⟨eSplit, hW_uni, hW_rank, hW_sig, _, hW_odd⟩ :=
        unitNorm_split_props L hUni x 1 (Or.inl rfl) hx
      obtain ⟨hW_p, hW_n⟩ := hW_sig rfl
      exact diagonal_extend_pos eSplit (ih _ (by omega) hW_uni
        ((isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mpr ⟨by omega, by omega⟩)
        (hW_odd ⟨u - x, Submodule.mem_orthogonalBilin.mpr fun _ hz ↦ by
          obtain ⟨c, rfl⟩ :=
            Submodule.mem_span_singleton.mp hz; simp [hxx']⟩ hx'odd)).some hW_p hW_n
    · obtain ⟨eSplit, hW_uni, hW_rank, _, hW_sig, hW_odd⟩ :=
        unitNorm_split_props L hUni y (-1) (Or.inr rfl) hy
      obtain ⟨hW_p, hW_n⟩ := hW_sig rfl
      exact diagonal_extend_neg eSplit (ih _ (by omega) hW_uni
        ((isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mpr ⟨by omega, by omega⟩)
        (hW_odd ⟨u + y, Submodule.mem_orthogonalBilin.mpr fun _ hz ↦ by
          obtain ⟨c, rfl⟩ :=
            Submodule.mem_span_singleton.mp hz; simp [hyy']⟩ hy'odd)).some hW_p hW_n

private lemma exists_clear_denominators {ι : Type*} [Finite ι] (s : ι → ℚ) :
    ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = (D : ℚ) * s i := by
  let _ := Fintype.ofFinite ι; let D : ℕ := ∏ i, (s i).den
  refine ⟨D, fun i ↦ ((D / (s i).den : ℕ) : ℤ) * (s i).num,
    Finset.prod_pos fun i _ ↦ (s i).den_pos, fun i ↦ ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_comm (s i), ← mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))]

private lemma exists_rat_cleared_vector_of_norm_zero {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) {z : V} (hz0 : z ≠ 0) (hz : L.norm z = 0) :
    ∃ u : L, u ≠ 0 ∧ L.integralNorm u = 0 := by
  let e := Module.finBasis ℤ L; let bL := e.extendOfIsFullLattice ℚ
  obtain ⟨D, k, hD_pos, hk⟩ := exists_clear_denominators fun i ↦ bL.repr z i
  let u : L := ∑ i, k i • e i
  have hu_cast : (u : V) = (D : ℚ) • z := by
    conv_rhs => rw [← bL.sum_repr z, Finset.smul_sum]
    simp only [u, Submodule.coe_sum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, hk i, smul_smul]; dsimp only [bL]
    rw [Basis.extendOfIsFullLattice_apply]
  refine ⟨u, fun h0 ↦ hz0 ((smul_eq_zero.mp (by rw [← hu_cast, h0,
    ZeroMemClass.coe_zero])).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')), ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [integralNorm_cast, hu_cast, TauCeti.IntegralLattice.norm_smul, hz, mul_zero, Int.cast_zero]

private lemma determinant_eq_toMatrix_det_sq_mul_prod_diag {V : Type u} [AddCommGroup V]
    [Module ℚ V] (L : TauCeti.IntegralLattice V) {r : ℕ} (e : Basis (Fin r) ℤ L)
    (w : Basis (Fin r) ℚ V) (hw : ∀ i j, i ≠ j → L.form (w i) (w j) = 0) :
    (L.determinant : ℚ) =
      (w.toMatrix (e.extendOfIsFullLattice ℚ)).det ^ 2 * ∏ i, L.form (w i) (w i) := by
  let bL := e.extendOfIsFullLattice ℚ; let P := w.toMatrix bL
  let d : Fin r → ℚ := fun i ↦ L.form (w i) (w i)
  have hmat : L.form.toMatrix bL = Pᵀ * Matrix.diagonal d * P := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Matrix.mul_apply]
    have hbL (k : Fin r) : bL k = ∑ l, P l k • w l := by
      simpa only [P, w.toMatrix_apply] using (w.sum_repr (bL k)).symm
    rw [hbL i, hbL j, LinearMap.BilinForm.sum_left]
    simp only [LinearMap.BilinForm.sum_right, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply,
      Finset.sum_eq_single l (fun k _ hkl ↦ by simp [hw k l hkl]) (by simp)]
    dsimp only [d]; ring
  rw [L.determinant_eq_gramDet e, L.intCast_gramDet e, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]; ring

private lemma exists_isotropic_of_indefinite_isUnimodular_rank_two {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) (hIndef : L.IsIndefinite)
    (hr : Module.finrank ℤ L = 2) : ∃ u : L, u ≠ 0 ∧ L.integralNorm u = 0 := by
  have := L.finiteDimensional
  obtain ⟨hsp, hsn⟩ := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos L).mp hIndef
  have hrank := isUnimodular_finrank_eq_sigPos_add_sigNeg hUni
  have hdetL : L.determinant = -1 := by
    rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, show L.sigNeg = 1 by omega,
      (L.isUnimodular_iff_discriminant_eq_one).mp hUni]; norm_num
  obtain ⟨w₀, hw₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  have hdim : Module.finrank ℚ V = 2 := by rw [← L.finrank_carrier, hr]
  let w : Basis (Fin 2) ℚ V := w₀.reindex (finCongr hdim)
  have hw : ∀ i j, i ≠ j → L.form (w i) (w j) = 0 := fun i j hij ↦ by
    simpa [w] using hw₀ (i := Fin.cast hdim.symm i) (j := Fin.cast hdim.symm j) (by simpa using hij)
  let e : Basis (Fin 2) ℤ L := (Module.finBasis ℤ L).reindex (finCongr hr)
  have hdet := determinant_eq_toMatrix_det_sq_mul_prod_diag L e w hw
  rw [hdetL, Fin.prod_univ_two] at hdet
  set P := w.toMatrix (e.extendOfIsFullLattice ℚ)
  set a := L.form (w 0) (w 0); set b := L.form (w 1) (w 1)
  have hP0 : P.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hdet
  let c : ℚ := (P.det)⁻¹
  have hab : a * b = -c ^ 2 := by dsimp [c]; field_simp [hP0]; linear_combination -hdet
  let z : V := c • w 0 + a • w 1
  have hz_ne : z ≠ 0 := fun hz0 ↦ ha0 (by simpa [z] using congrArg (fun v ↦ w.repr v 1) hz0)
  have hz_iso : L.norm z = 0 := by
    rw [norm_apply]; simp only [z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hw 0 1 (by decide), hw 1 0 (by decide), mul_zero, add_zero, zero_add]
    linear_combination a * hab
  exact exists_rat_cleared_vector_of_norm_zero L hz_ne hz_iso

/-- **Rank-2 even indefinite unimodular classification**: every rank-`2` even indefinite
unimodular lattice is isometric to the hyperbolic plane `H`. -/
theorem evenIndefiniteUnimodular_rankTwo_iso_hyperbolicPlane {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) (hEven : L.IsEven)
    (hIndef : L.IsIndefinite) (hr : Module.finrank ℤ L = 2) :
    Nonempty (Isometry L hyperbolicPlane) := by
  obtain ⟨u₀, hu₀_ne, hu₀_iso⟩ :=
    exists_isotropic_of_indefinite_isUnimodular_rank_two hUni hIndef hr
  obtain ⟨g, u, hg_pos, hgu, _, hu_prim⟩ := exists_primitive_smul_eq L hu₀_ne
  have hu_iso : L.integralNorm u = 0 := by
    have h2 := congrArg L.integralNorm hgu; rw [integralNorm_zsmul, hu₀_iso] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg_pos.ne'))
  obtain ⟨v, huv⟩ := exists_integralForm_eq_one_of_primitive hUni hu_prim
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp ((L.even_integralNorm_iff v).mpr
    (hEven.exists_norm_eq_two_mul v))
  let v₀ : L := v - m • u
  have huu : L.integralForm u u = 0 := by simpa [integralNorm_apply] using hu_iso
  have huv₀ : L.integralForm u v₀ = 1 := by simp [v₀, huv, huu]
  have hv₀u : L.integralForm v₀ u = 1 := (L.isSymm_integralForm.eq v₀ u).trans huv₀
  have hv₀v₀ : L.integralForm v₀ v₀ = 0 := by
    rw [← integralNorm_apply]
    simp only [v₀, integralNorm_sub, integralNorm_zsmul, map_smul, smul_eq_mul, hu_iso, hm,
      L.isSymm_integralForm.eq v u, huv]; ring
  let bvec : Fin 2 → L := ![u, v₀]
  have hli_Q : LinearIndependent ℚ (fun i ↦ (bvec i : V)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hform (w : L) := congrArg (fun x : V ↦ L.form x (w : V)) hc
    fin_cases i
    · simpa [bvec, ← integralForm_cast, huv₀, hv₀v₀] using hform v₀
    · simpa [bvec, ← integralForm_cast, huu, hv₀u] using hform u
  have := L.finiteDimensional
  have hspan_Q : Submodule.span ℚ (Set.range fun i ↦ (bvec i : V)) = ⊤ :=
    hli_Q.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, ← L.finrank_carrier, hr])
  have hb_li : LinearIndependent ℤ bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hq : (∑ j, (c j : ℚ) • (bvec j : V)) = 0 := by
      have h0 := congrArg (fun x : L ↦ (x : V)) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h0
      exact (Finset.sum_congr rfl fun j _ ↦ Int.cast_smul_eq_zsmul ℚ (c j) (bvec j : V)).trans h0
    exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_Q _ hq i)
  have hb_span : ⊤ ≤ Submodule.span ℤ (Set.range bvec) := by
    intro x _; let a := L.integralForm x v₀; let b := L.integralForm x u
    let y : L := x - a • u - b • v₀
    have hbi (k : Fin 2) : L.integralForm y (bvec k) = 0 := by
      fin_cases k <;> simp [bvec, y, a, b, huu, huv₀, hv₀u, hv₀v₀]
    have hy0 : y = 0 := by
      have hy_ker : (y : V) ∈ LinearMap.ker L.form := by
        rw [LinearMap.mem_ker, ← LinearMap.ker_eq_top, eq_top_iff, ← hspan_Q, Submodule.span_le]
        rintro _ ⟨i, rfl⟩; simp [← integralForm_cast, hbi i]
      rw [hUni.nondegenerate.ker_eq_bot] at hy_ker; exact Subtype.ext (by simpa using hy_ker)
    rw [show x = a • u + b • v₀ from sub_eq_zero.mp (by rw [← hy0]; dsimp [y]; abel)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact ⟨Isometry.ofGramMatrixEq (Basis.mk hb_li hb_span) hyperbolicPlaneBasis <| by
    rw [TauCeti.IntegralLattice.gramMatrix_hyperbolicPlaneBasis]; ext i j; rw [gramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [bvec, huu, huv₀, hv₀u, hv₀v₀]⟩

section RatMeyerHelpers

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  QuadraticMap TauCeti

private lemma exists_sq_sub_mul_sq_of_ternary_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {c₀ c₁ c₂ : F} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {X : Fin 3 → F}
    (hX0 : X ≠ 0) (hX : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) + c₂ * (X 2 * X 2) = 0) :
    ∃ x y : F, -(c₂ / c₀) = x ^ 2 - (-(c₁ / c₀)) * y ^ 2 := by
  by_cases hX2 : X 2 = 0
  · have hX1 : X 1 ≠ 0 := fun h1 ↦ hX0 <| funext fun i ↦ by
      fin_cases i <;> [exact (mul_eq_zero.mp (by simpa [h1, hX2] using hX)).elim
        (absurd · hc₀) mul_self_eq_zero.mp; exact h1; exact hX2]
    have hX0' : X 0 ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (by simpa [h0, hX2] using hX)).elim
      (absurd · hc₁) fun h ↦ hX1 (mul_self_eq_zero.mp h)
    set s : F := X 0 / X 1; have hs0 : s ≠ 0 := div_ne_zero hX0' hX1
    have hs2 : s ^ 2 = -(c₁ / c₀) := by
      have h01 : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) = 0 := by simpa [hX2] using hX
      simp only [s]; field_simp [hc₀, hX1]; linear_combination h01
    refine ⟨(-(c₂ / c₀) + 1) / 2, (-(c₂ / c₀) - 1) / (2 * s), ?_⟩
    rw [← hs2]; field_simp [h2, hs0]; ring
  · exact ⟨X 0 / X 2, X 1 / X 2, by field_simp [hc₀, hX2]; linear_combination -hX⟩

private lemma ternary_sq_sub_of_not_aniso {K F : Type*} [Field K] [Field F] [CharZero F]
    (φ : K →+* F) (hφ : Function.Injective φ) (w : Fin 3 → Kˣ)
    (h : ¬ (weightedSumSquares F (fun i ↦ φ (w i : K))).Anisotropic) :
    ∃ x y : F, φ (-((w 2 : K) / (w 0 : K))) = x ^ 2 - φ (-((w 1 : K) / (w 0 : K))) * y ^ 2 := by
  obtain ⟨X, hX0, hX⟩ := (not_anisotropic_iff_exists _).mp h
  rw [weightedSumSquares_apply, Fin.sum_univ_three] at hX
  simpa [map_neg, map_div₀] using exists_sq_sub_mul_sq_of_ternary_zero two_ne_zero
    ((map_ne_zero_iff φ hφ).mpr (w 0).ne_zero) ((map_ne_zero_iff φ hφ).mpr (w 1).ne_zero)
    hX0 (by simpa [smul_eq_mul] using hX)

private theorem not_anisotropic_presentedForm_three {K : Type} [Field K] [NumberField K]
    (p : RegularFormPresentation K) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) : ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p; dsimp only at hp; subst hp
  rw [QuadraticForm.isLocallyIsotropic_iff] at hloc
  let d : K := -((w 1 : K) / (w 0 : K)); let a : Kˣ := -(w 2 / w 0)
  by_cases hd : IsSquare d
  · obtain ⟨s, hs⟩ := hd
    refine (not_anisotropic_iff_exists _).mpr ⟨![s, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
    rw [presentedForm_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, mul_one, add_zero]
    rw [show s * s = -((w 1 : K) / (w 0 : K)) from hs.symm]; field_simp [(w 0).ne_zero]; ring
  · have hlocal : (∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) (a : K) =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2) ∧
        ∀ u : InfinitePlace K, ∃ x y : u.Completion,
          algebraMap K u.Completion (a : K) = x ^ 2 - algebraMap K u.Completion d * y ^ 2 := by
      refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
      · have hv := hloc.1 v
        rw [presentedForm_eq_weightedSumSquares_coe,
          Equivalent.anisotropic_iff ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩] at hv
        have hinj := (algebraMap K (v.adicCompletion K)).injective
        have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap hinj
        simpa [a, d] using ternary_sq_sub_of_not_aniso (algebraMap K (v.adicCompletion K)) hinj w hv
      · by_cases hur : u.IsReal
        · have hu := hloc.2 ⟨u, hur⟩
          rw [presentedForm_eq_weightedSumSquares_coe, Equivalent.anisotropic_iff
            ⟨QuadraticForm.atRealPlaceWeightedSumSquares ⟨u, hur⟩ _⟩] at hu
          obtain ⟨xr, yr, hxy⟩ := ternary_sq_sub_of_not_aniso (embedding_of_isReal hur)
            (embedding_of_isReal hur).injective w hu
          let e : u.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hur
          have he_alg (z : K) : e (algebraMap K u.Completion z) = embedding_of_isReal hur z := by
            simp only [e, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
              AbsoluteValue.Completion.algebraMap_def]
            exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hur _).trans rfl
          refine ⟨e.symm xr, e.symm yr, e.injective (by simpa [he_alg, a, d] using hxy)⟩
        · let e : u.Completion ≃+* ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (InfinitePlace.not_isReal_iff_isComplex.mp hur)
          obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (e (algebraMap K u.Completion (a : K)))
          refine ⟨e.symm z, 0, e.injective (by simpa [pow_two] using hz)⟩
    obtain ⟨x, y, hxy⟩ :=
      (ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd a).mpr hlocal
    refine (not_anisotropic_iff_exists _).mpr ⟨![x, y, 1], fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
    rw [presentedForm_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, pow_two, a, d, Units.val_neg, Units.val_div_eq_div_val] at hxy ⊢
    field_simp [(w 0).ne_zero] at hxy; linear_combination -hxy

private theorem not_anisotropic_of_isLocallyIsotropic_of_three_le_aux {K : Type} [Field K]
    [NumberField K] : ∀ n : ℕ, 3 ≤ n → ∀ {V : Type} [AddCommGroup V] [Module K V],
      ∀ (Q : _root_.QuadraticForm K V), Module.finrank K V = n → Q.IsLocallyIsotropic →
        ¬ Q.Anisotropic := by
  intro n hn; induction n using Nat.strong_induction_on with | ind n ih =>
    intro V _ _ Q hV hloc
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    by_cases hQ : Q.Nondegenerate
    swap; · exact fun hani ↦ hQ (QuadraticMap.Anisotropic.nondegenerate hani)
    rcases eq_or_lt_of_le hn with rfl | hn4
    · obtain ⟨p, ⟨e⟩⟩ := exists_presentedForm_equivalent Q hQ
      rw [Equivalent.anisotropic_iff ⟨e⟩]
      exact not_anisotropic_presentedForm_three p
        (by simpa [hV] using e.toLinearEquiv.finrank_eq.symm)
        ((QuadraticForm.QuadraticMap.Equivalent.isLocallyIsotropic_iff ⟨e⟩).mp hloc)
    rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | _
    · exact QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary hQ hV hloc
        fun _ _ _ p hp hploc ↦ not_anisotropic_presentedForm_three p hp hploc
    · exact QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega)
        hloc fun p _ hploc ↦ ih p.1 (by omega) (by omega) (presentedForm p)
          (Module.finrank_fin_fun K) hploc

private lemma not_anisotropic_atRealPlace_of_exists_pos_neg {V : Type*} [AddCommGroup V]
    [Module ℚ V] {Q : _root_.QuadraticForm ℚ V} (h : ∃ u v : V, 0 < Q u ∧ Q v < 0)
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    ¬ (Q.atRealPlace w).Anisotropic := by
  intro _ hani; obtain ⟨u, v, hu, hv⟩ := h
  obtain ⟨x, hx⟩ := Set.mem_range.mp ((represents_iff (Q.atRealPlace w)
    (embedding_of_isReal w.2 (Q u))).mp (((represents_iff Q (Q u)).mpr ⟨u, rfl⟩).atRealPlace w))
  obtain ⟨y, hy⟩ := Set.mem_range.mp ((represents_iff (Q.atRealPlace w)
    (embedding_of_isReal w.2 (Q v))).mp (((represents_iff Q (Q v)).mpr ⟨v, rfl⟩).atRealPlace w))
  have hu_r : (0 : ℝ) < embedding_of_isReal w.2 (Q u) := by simpa only [eq_ratCast, Rat.cast_pos]
  have hv_r : embedding_of_isReal w.2 (Q v) < (0 : ℝ) := by
    simpa only [eq_ratCast, Rat.cast_lt_zero]
  rcases (QuadraticForm.anisotropic_iff_posDef_or_negDef _).mp hani with hpos | hneg
  · linarith [hpos y fun hy0 ↦ by rw [hy0, map_zero] at hy; linarith]
  · have := hneg x fun hx0 ↦ by rw [hx0, map_zero] at hx; linarith
    simp only [neg_apply] at this; linarith

private lemma exists_isotropic_of_five_le_finrank_of_indefinite {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hIndef : L.IsIndefinite)
    (hRank : 5 ≤ Module.finrank ℤ L) : ∃ u : L, u ≠ 0 ∧ L.integralNorm u = 0 := by
  have := L.finiteDimensional; let r := Module.finrank ℚ V
  have hr5 : 5 ≤ r := by dsimp only [r]; rw [← L.finrank_carrier]; exact hRank
  let e : Basis (Fin r) ℚ V := Module.finBasis ℚ V
  let Q : _root_.QuadraticForm ℚ (Fin r → ℚ) := L.norm.comp e.equivFun.symm.toLinearMap
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := L.isIndefinite_iff_exists_pos_and_exists_neg.mp hIndef
  have hind : ∃ u v : Fin r → ℚ, 0 < Q u ∧ Q v < 0 :=
    ⟨e.equivFun x, e.equivFun y, by simpa [Q, norm_apply] using hx,
      by simpa [Q, norm_apply] using hy⟩
  have hloc : Q.IsLocallyIsotropic := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q
      (by simpa [Module.finrank_fin_fun] using hr5), fun w ↦ ?_⟩
    let _ : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    exact not_anisotropic_atRealPlace_of_exists_pos_neg hind w
  obtain ⟨z, hz0, hz⟩ := (not_anisotropic_iff_exists Q).mp
    (not_anisotropic_of_isLocallyIsotropic_of_three_le_aux r (by omega) Q
      (Module.finrank_fin_fun ℚ) hloc)
  exact exists_rat_cleared_vector_of_norm_zero L
    (fun h ↦ hz0 (e.equivFun.symm.injective (h.trans (map_zero _).symm))) hz

end RatMeyerHelpers

private lemma exists_abs_integralNorm_le_one_of_rank_three_or_four {V : Type u} [AddCommGroup V]
    [Module ℚ V] {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) {r : ℕ}
    (hr : Module.finrank ℤ L = r) (hr34 : r = 3 ∨ r = 4) :
    ∃ x : L, x ≠ 0 ∧ (L.integralNorm x = -1 ∨ L.integralNorm x = 0 ∨ L.integralNorm x = 1) := by
  classical
  have := L.finiteDimensional; have : L.IsNondegenerate := ⟨hUni.nondegenerate⟩
  obtain ⟨w₀, hw₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  have hdim : Module.finrank ℚ V = r := by rw [← L.finrank_carrier, hr]
  let w : Basis (Fin r) ℚ V := w₀.reindex (finCongr hdim)
  have hw : ∀ i j, i ≠ j → L.form (w i) (w j) = 0 := fun i j hij ↦ by
    simpa [w] using hw₀ (i := Fin.cast hdim.symm i) (j := Fin.cast hdim.symm j) (by simpa using hij)
  let e : Basis (Fin r) ℤ L := (Module.finBasis ℤ L).reindex (finCongr hr)
  let bL := e.extendOfIsFullLattice ℚ; let P := w.toMatrix bL
  let d : Fin r → ℚ := fun i ↦ L.form (w i) (w i)
  have hdet_abs : |(L.determinant : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp ((L.isUnimodular_iff_isUnit_determinant).mp hUni) with h | h <;>
      simp [h]
  have hdet_r : (P.det : ℝ) ^ 2 * ∏ i, |(d i : ℝ)| = 1 := by
    have hr1 := congrArg (fun q : ℚ ↦ |(q : ℝ)|)
      (determinant_eq_toMatrix_det_sq_mul_prod_diag L e w hw)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod, hdet_abs, abs_mul,
      abs_sq, Finset.abs_prod] at hr1; simpa using hr1.symm
  let T : L →ₗ[ℤ] EuclideanSpace ℝ (Fin r) :=
    { toFun x := WithLp.toLp 2 fun i ↦ √|(d i : ℝ)| * (w.repr (x : V) i : ℝ)
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp [mul_left_comm] }
  have hT_bound (x : L) : |(L.integralNorm x : ℝ)| ≤ ‖T x‖ ^ 2 := by
    have hexp : L.form (x : V) (x : V) = ∑ i, d i * (w.repr (x : V) i) ^ 2 := by
      conv_lhs => rw [← w.sum_repr (x : V)]
      simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hw _ _ hji]) (by simp)]
        dsimp only [d]; ring
    have hexp_r : ((L.integralNorm x : ℤ) : ℝ) = ∑ i, (d i : ℝ) * (w.repr (x : V) i : ℝ) ^ 2 := by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (by rw [L.integralNorm_cast, norm_apply, hexp] :
        ((L.integralNorm x : ℤ) : ℚ) = ∑ i, d i * (w.repr (x : V) i) ^ 2)
      simpa only [Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using h1
    rw [hexp_r, PiLp.norm_sq_eq_of_L2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Real.norm_eq_abs, abs_mul, abs_sq, sq_abs, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  let A : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i ↦ √|(d i : ℝ)|) * P.map (algebraMap ℚ ℝ)
  have hAdet_abs : |A.det| = 1 := by
    have hAdet : A.det = (∏ i, √|(d i : ℝ)|) * (P.det : ℝ) := by
      simp only [A, Matrix.det_mul, Matrix.det_diagonal]; congr 1; exact (RingHom.map_det _ P).symm
    have hsq : A.det ^ 2 = 1 := by
      rw [hAdet, mul_pow, ← Finset.prod_pow]; simp_rw [Real.sq_sqrt (abs_nonneg _)]; linarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hAu : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (by rw [← abs_ne_zero, hAdet_abs]; exact one_ne_zero)
  let o := EuclideanSpace.basisFun (Fin r) ℝ
  let eA : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearEquiv.ofLinearMap (Matrix.toLin o.toBasis o.toBasis A)
      (Matrix.toLin o.toBasis o.toBasis A⁻¹)
      (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv A hAu, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul A hAu, Matrix.toLin_one])
  let bU : Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := o.toBasis.map eA
  have hAij (i j : Fin r) : A i j = √|(d i : ℝ)| * (w.repr (e j : V) i : ℝ) := by
    simp [A, Matrix.mul_apply, Matrix.diagonal_apply, P, w.toMatrix_apply, bL,
      Basis.extendOfIsFullLattice_apply]
  have hbU_eq (j : Fin r) : bU j = T (e j) := by
    ext i; have h1 : (eA (o.toBasis j) : Fin r → ℝ) i = A i j := by
      rw [show eA (o.toBasis j) = Matrix.toLin o.toBasis o.toBasis A (o.toBasis j) from rfl,
        Matrix.toLin_self, WithLp.ofLp_sum, Finset.sum_apply]
      simp [o, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    exact h1.trans (hAij i j)
  have hbU_det : |o.toBasis.det bU| = 1 := by
    have hmat : o.toBasis.toMatrix bU = A := by
      ext i j; rw [o.toBasis.toMatrix_apply, o.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, hbU_eq j]; exact (hAij i j).symm
    rw [Basis.det_apply, hmat, hAdet_abs]
  have hvol_ball : volume (ZSpan.fundamentalDomain bU) * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin r)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) (Real.sqrt 2)) := by
    rw [ZSpan.measure_fundamentalDomain bU volume o.toBasis, hbU_det, ENNReal.ofReal_one, one_mul,
      o.volume_fundamentalDomain, one_mul, finrank_euclideanSpace_fin]
    have hpi := Real.pi_gt_three
    rcases hr34 with rfl | rfl
    · rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg 2) 3),
        show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num, ENNReal.ofReal_lt_ofReal_iff]
      · have hsq : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
        nlinarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
      · positivity
    · rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp), finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg 2) 4),
        show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num, ENNReal.ofReal_lt_ofReal_iff]
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num [Nat.factorial]; nlinarith
      · positivity
  have : Countable (Submodule.span ℤ (Set.range bU)).toAddSubgroup :=
    (inferInstance : Countable (Submodule.span ℤ (Set.range bU)))
  obtain ⟨v, hv0, hv_ball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' bU volume)
      (fun x hx ↦ by simpa using hx) (convex_ball 0 _) hvol_ball
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp v.2
  let x : L := ∑ i, c i • e i
  have hTx : T x = (v : EuclideanSpace ℝ (Fin r)) := by simp [x, ← hbU_eq, hc]
  have hx0 : x ≠ 0 := fun h0 ↦ hv0 (Subtype.ext (by simp [← hTx, h0]))
  have hnorm_sq : ‖T x‖ ^ 2 < 2 := by
    have hlt : ‖T x‖ < Real.sqrt 2 := mem_ball_zero_iff.mp (hTx.symm ▸ hv_ball)
    have h1 := sq_lt_sq' (by linarith [norm_nonneg (T x), Real.sqrt_nonneg 2]) hlt
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hint_abs : |L.integralNorm x| < 2 := by exact_mod_cast (hT_bound x).trans_lt hnorm_sq
  rw [abs_lt] at hint_abs; exact ⟨x, hx0, by omega⟩

private lemma diagonal_of_split_posDef {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {x : L}
    {W : TauCeti.IntegralLattice (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (ℤ ∙ x)))}
    (eSplit : Isometry ((rankOne (-1)).orthogonalSum W) L) (hW_uni : W.IsUnimodular)
    (hWp : W.sigPos = L.sigPos) (hWn : W.sigNeg + 1 = L.sigNeg)
    (hW_r : Module.finrank ℤ W ≤ 5) (hWn0 : W.sigNeg = 0) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨eU⟩ := IsPosDef.nonempty_isometry_unitLattice_of_isUnimodular_of_finrank_le_five
    ((W.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero).mpr
      ⟨isUnimodular_sigNull_eq_zero hW_uni, hWn0⟩) hW_uni hW_r
  have hW_p : Module.finrank ℤ W = L.sigPos := by
    rw [isUnimodular_finrank_eq_sigPos_add_sigNeg hW_uni, hWn0, add_zero, hWp]
  obtain ⟨em1⟩ := pi_rankOne_one_iso (-1)
  exact ⟨eSplit.symm.trans ((Isometry.orthogonalSumComm (rankOne (-1)) W).trans
    ((eU.symm.trans ((Isometry.ofEq (unitLattice_eq_pi_rankOne_one _)).trans
      (Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
        (finCongr hW_p)))).orthogonalSum
      (em1.trans (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1))
        (finCongr (by omega))))))⟩

private lemma diagonal_of_split_negDef {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {x : L}
    {W : TauCeti.IntegralLattice (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (ℤ ∙ x)))}
    (eSplit : Isometry ((rankOne 1).orthogonalSum W) L) (hW_uni : W.IsUnimodular)
    (hWp : W.sigPos + 1 = L.sigPos) (hWn : W.sigNeg = L.sigNeg)
    (hW_r : Module.finrank ℤ W ≤ 5) (hWp0 : W.sigPos = 0) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨eU⟩ := IsPosDef.nonempty_isometry_unitLattice_of_isUnimodular_of_finrank_le_five
    ((isPosDef_neg_iff W).mpr ((W.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero).mpr
      ⟨hWp0, isUnimodular_sigNull_eq_zero hW_uni⟩)) (isUnimodular_neg hW_uni)
    (by rw [finrank_neg]; exact hW_r)
  have hW_n : Module.finrank ℤ ↥(-W) = L.sigNeg := by
    rw [finrank_neg, isUnimodular_finrank_eq_sigPos_add_sigNeg hW_uni, hWp0, zero_add, hWn]
  have eNegU := eU.smul (-1); rw [← neg_def, ← neg_def, neg_neg] at eNegU
  obtain ⟨e1⟩ := pi_rankOne_one_iso 1
  exact ⟨eSplit.symm.trans ((e1.trans (Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
    (finCongr (by omega)))).orthogonalSum (eNegU.symm.trans ((Isometry.ofEq
      (neg_unitLattice_eq_pi_rankOne_neg_one _)).trans
      (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1)) (finCongr hW_n)))))⟩

private lemma diagonal_of_split_even_le_three {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {x : L}
    {W : TauCeti.IntegralLattice (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (ℤ ∙ x)))}
    {s : ℤ} (hs : s = 1 ∨ s = -1) (eSplit : Isometry ((rankOne s).orthogonalSum W) L)
    (hW_uni : W.IsUnimodular) (hW_indef : W.IsIndefinite) (hWev : W.IsEven)
    (hW_le3 : Module.finrank ℤ W ≤ 3)
    (hs_sig : (s = 1 → W.sigPos + 1 = L.sigPos ∧ W.sigNeg = L.sigNeg) ∧
      (s = -1 → W.sigPos = L.sigPos ∧ W.sigNeg + 1 = L.sigNeg)) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  have h8 := vanDerBlij_evenUnimodular_sigModEight hWev hW_uni
  have hW_sum := isUnimodular_finrank_eq_sigPos_add_sigNeg hW_uni
  obtain ⟨hsp, hsn⟩ := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos W).mp hW_indef
  have hW_r2 : Module.finrank ℤ W = 2 ∧ W.sigPos = 1 ∧ W.sigNeg = 1 := by
    rcases h8 with ⟨k, hk⟩; exact ⟨by omega, by omega, by omega⟩
  obtain ⟨eWH⟩ := evenIndefiniteUnimodular_rankTwo_iso_hyperbolicPlane hW_uni hWev hW_indef hW_r2.1
  obtain ⟨e1p⟩ := pi_rankOne_one_iso 1; obtain ⟨e1m⟩ := pi_rankOne_one_iso (-1)
  rcases hs with rfl | rfl
  · obtain ⟨hWp, hWn⟩ := hs_sig.1 rfl
    obtain ⟨eH1⟩ := hyperbolicPlane_orthogonalSum_rankOne_one_iso
    obtain ⟨e2p⟩ := rankOne_orthogonalSum_pi_iso 1 1
    exact ⟨(((eSplit.symm.trans (Isometry.orthogonalSumComm _ _)).trans
      (eWH.orthogonalSum (Isometry.refl _))).trans eH1).trans
      ((((Isometry.refl _).orthogonalSum e1p).trans
        (e2p.trans (Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
          (finCongr (by omega))))).orthogonalSum
        (e1m.trans (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1))
          (finCongr (by omega)))))⟩
  · obtain ⟨hWp, hWn⟩ := hs_sig.2 rfl
    obtain ⟨eHm1⟩ := hyperbolicPlane_orthogonalSum_rankOne_neg_one_iso
    obtain ⟨e2m⟩ := rankOne_orthogonalSum_pi_iso (-1) 1
    exact ⟨(((eSplit.symm.trans (Isometry.orthogonalSumComm _ _)).trans
      (eWH.orthogonalSum (Isometry.refl _))).trans eHm1).trans
      ((Isometry.orthogonalSumComm _ _).trans
        ((e1p.trans (Isometry.piCongrLeft (fun _ : Fin L.sigPos ↦ rankOne 1)
          (finCongr (by omega)))).orthogonalSum
        (((Isometry.refl _).orthogonalSum e1m).trans
          (e2m.trans (Isometry.piCongrLeft (fun _ : Fin L.sigNeg ↦ rankOne (-1))
            (finCongr (by omega)))))))⟩

private lemma diagonal_split_step {V : Type u} [AddCommGroup V] [Module ℚ V]
    {M : TauCeti.IntegralLattice V} (hM_uni : M.IsUnimodular) (hM_rank : Module.finrank ℤ M ≤ 4)
    (hsp : 0 < M.sigPos) (hsn : 0 < M.sigNeg) {x : M} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : M.integralNorm x = s)
    (hIH : ∀ {V'' : Type u} [AddCommGroup V''] [Module ℚ V''] (N : TauCeti.IntegralLattice V''),
      Module.finrank ℤ N < Module.finrank ℤ M → N.IsUnimodular → N.IsIndefinite → ¬ N.IsEven →
      Nonempty (Isometry N ((pi fun _ : Fin N.sigPos ↦ rankOne 1).orthogonalSum
        (pi fun _ : Fin N.sigNeg ↦ rankOne (-1))))) :
    Nonempty (Isometry M ((pi fun _ : Fin M.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin M.sigNeg ↦ rankOne (-1)))) := by
  obtain ⟨eSplit, hW_uni, hW_rank, hp1, hm1, _⟩ := unitNorm_split_props M hM_uni x s hs hx
  set W := ofIntegralForm (M.integralForm.restrict (M.integralForm.orthogonal (ℤ ∙ x)))
    (M.isSymm_integralForm.restrict _)
  have hW_sum := isUnimodular_finrank_eq_sigPos_add_sigNeg hW_uni
  rcases hs with rfl | rfl
  · obtain ⟨hWp, hWn⟩ := hp1 rfl
    by_cases hWp0 : W.sigPos = 0
    · exact diagonal_of_split_negDef eSplit hW_uni hWp hWn (by omega) hWp0
    · have hW_ind := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos W).mpr
        ⟨Nat.pos_of_ne_zero hWp0, by omega⟩
      exact (em W.IsEven).elim
        (fun hWev ↦ diagonal_of_split_even_le_three (Or.inl rfl) eSplit hW_uni hW_ind hWev
          (by omega) ⟨hp1, hm1⟩)
        fun hWev ↦ diagonal_extend_pos eSplit (hIH W (by omega) hW_uni hW_ind hWev).some hWp hWn
  · obtain ⟨hWp, hWn⟩ := hm1 rfl
    by_cases hWn0 : W.sigNeg = 0
    · exact diagonal_of_split_posDef eSplit hW_uni hWp hWn (by omega) hWn0
    · have hW_ind := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos W).mpr
        ⟨by omega, Nat.pos_of_ne_zero hWn0⟩
      exact (em W.IsEven).elim
        (fun hWev ↦ diagonal_of_split_even_le_three (Or.inr rfl) eSplit hW_uni hW_ind hWev
          (by omega) ⟨hp1, hm1⟩)
        fun hWev ↦ diagonal_extend_neg eSplit (hIH W (by omega) hW_uni hW_ind hWev).some hWp hWn

/-- **Classification of indefinite odd unimodular lattices**: every indefinite odd unimodular
integral lattice `L` is isometric to `p⟨1⟩ ⊕ q⟨-1⟩`, where `p = L.sigPos` and `q = L.sigNeg`. -/
theorem indefiniteOddUnimodular_diagonalIso {V : Type u} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hUni : L.IsUnimodular) (hIndef : L.IsIndefinite)
    (hOdd : ¬ L.IsEven) :
    Nonempty (Isometry L ((pi fun _ : Fin L.sigPos ↦ rankOne 1).orthogonalSum
      (pi fun _ : Fin L.sigNeg ↦ rankOne (-1)))) := by
  have hmain : ∀ n : ℕ, ∀ {V' : Type u} [AddCommGroup V'] [Module ℚ V']
      (M : TauCeti.IntegralLattice V'), Module.finrank ℤ M = n →
      M.IsUnimodular → M.IsIndefinite → ¬ M.IsEven →
      Nonempty (Isometry M ((pi fun _ : Fin M.sigPos ↦ rankOne 1).orthogonalSum
        (pi fun _ : Fin M.sigNeg ↦ rankOne (-1)))) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro V' _ _ M hM_rank hM_uni hM_indef hM_odd
      obtain ⟨hsp, hsn⟩ := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos M).mp hM_indef
      have hM_sum := isUnimodular_finrank_eq_sigPos_add_sigNeg hM_uni
      have hIH : ∀ {V'' : Type u} [AddCommGroup V''] [Module ℚ V'']
          (N : TauCeti.IntegralLattice V''), Module.finrank ℤ N < Module.finrank ℤ M →
          N.IsUnimodular → N.IsIndefinite → ¬ N.IsEven →
          Nonempty (Isometry N ((pi fun _ : Fin N.sigPos ↦ rankOne 1).orthogonalSum
            (pi fun _ : Fin N.sigNeg ↦ rankOne (-1)))) :=
        fun N hNlt ↦ ih (Module.finrank ℤ N) (by omega) N rfl
      rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
      · exact indefiniteOddUnimodular_of_primitive_isotropic hM_uni hM_indef hM_odd
          (exists_isotropic_of_indefinite_isUnimodular_rank_two hM_uni hM_indef hM_rank) hIH
      rcases lt_or_ge n 5 with hn4 | _
      · obtain ⟨x, hx0, hxn⟩ :=
          exists_abs_integralNorm_le_one_of_rank_three_or_four hM_uni hM_rank (by omega)
        rcases hxn with hx_m1 | hx_0 | hx_1
        · exact diagonal_split_step hM_uni (by omega) hsp hsn (Or.inr rfl) hx_m1 hIH
        · exact indefiniteOddUnimodular_of_primitive_isotropic hM_uni hM_indef hM_odd
            ⟨x, hx0, hx_0⟩ hIH
        · exact diagonal_split_step hM_uni (by omega) hsp hsn (Or.inl rfl) hx_1 hIH
      · exact indefiniteOddUnimodular_of_primitive_isotropic hM_uni hM_indef hM_odd
          (exists_isotropic_of_five_le_finrank_of_indefinite hM_indef (by omega)) hIH
  exact hmain (Module.finrank ℤ L) L rfl hUni hIndef hOdd

/-! ## Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the hyperbolic plane `H` is even, unimodular, and indefinite of rank `2`
and signature `(1, 0, 1)`. -/
theorem hyperbolicPlane_witness :
    hyperbolicPlane.IsEven ∧ hyperbolicPlane.IsUnimodular ∧ hyperbolicPlane.IsIndefinite ∧
      Module.finrank ℤ hyperbolicPlane = 2 ∧
      hyperbolicPlane.sigPos = 1 ∧ hyperbolicPlane.sigNeg = 1 := by
  have hsig := hyperbolicPlane_signature; simp only [signature, Prod.mk.injEq] at hsig
  exact ⟨isEven_hyperbolicPlane, (isUnimodular_iff_discriminant_eq_one _).mpr
    hyperbolicPlane_discriminant, isIndefinite_hyperbolicPlane,
    by rw [hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun], hsig.1, hsig.2.2⟩

/-- Non-vacuity witness: the root lattice `E₈` is even, unimodular, and positive definite of rank
`8` and signature `(8, 0, 0)`. -/
theorem typeE₈RootLattice_witness :
    typeE₈RootLattice.IsEven ∧ typeE₈RootLattice.IsUnimodular ∧ typeE₈RootLattice.IsPosDef ∧
      Module.finrank ℤ typeE₈RootLattice = 8 ∧
      typeE₈RootLattice.sigPos = 8 ∧ typeE₈RootLattice.sigNeg = 0 := by
  have hr : Module.finrank ℤ typeE₈RootLattice = 8 := by
    rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun]
  have hsig := isPosDef_typeE₈RootLattice.signature_eq; rw [hr] at hsig
  simp only [signature, Prod.mk.injEq] at hsig
  exact ⟨isEven_typeE₈RootLattice, isUnimodular_typeE₈RootLattice, isPosDef_typeE₈RootLattice,
    hr, hsig.1, hsig.2.2⟩

/-- Non-vacuity witness: `⟨1⟩ ⊕ ⟨-1⟩` is an odd indefinite unimodular lattice of signature
`(1, 0, 1)`. -/
theorem rankOne_one_orthogonalSum_rankOne_neg_one_witness :
    let L := (rankOne 1).orthogonalSum (rankOne (-1))
    L.IsUnimodular ∧ L.IsIndefinite ∧ ¬ L.IsEven ∧ L.sigPos = 1 ∧ L.sigNeg = 1 := by
  intro L; have h1 := rankOne_signature_of_pos (a := 1) one_pos
  have h2 := rankOne_signature_of_neg (a := -1) (by omega)
  simp only [signature, Prod.mk.injEq] at h1 h2
  refine ⟨by rw [isUnimodular_iff_isUnit_determinant, determinant_orthogonalSum,
      rankOne_determinant, rankOne_determinant]; norm_num,
    (isIndefinite_iff_sigPos_pos_and_sigNeg_pos L).mpr ⟨by rw [sigPos_orthogonalSum]; omega,
      by rw [sigNeg_orthogonalSum]; omega⟩,
    fun h ↦ by rw [isEven_orthogonalSum_iff, isEven_rankOne_iff] at h; norm_num at h,
    by rw [sigPos_orthogonalSum]; omega, by rw [sigNeg_orthogonalSum]; omega⟩

/-- Non-vacuity witness: `⟨1⟩ ⊕ (-E₈)` is an odd indefinite unimodular lattice of signature
`(1, 0, 8)`. -/
theorem rankOne_one_orthogonalSum_negE8_witness :
    let L := (rankOne 1).orthogonalSum (-typeE₈RootLattice)
    L.IsUnimodular ∧ L.IsIndefinite ∧ ¬ L.IsEven ∧ L.sigPos = 1 ∧ L.sigNeg = 8 := by
  intro L; have h1 := rankOne_signature_of_pos (a := 1) one_pos
  have h2 := isPosDef_typeE₈RootLattice.signature_eq
  rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun] at h2
  simp only [signature, Prod.mk.injEq] at h1 h2
  have hsp : L.sigPos = 1 := by rw [sigPos_orthogonalSum, TauCeti.IntegralLattice.sigPos_neg]; omega
  have hsn : L.sigNeg = 8 := by rw [sigNeg_orthogonalSum, TauCeti.IntegralLattice.sigNeg_neg]; omega
  refine ⟨by
    rw [isUnimodular_iff_isUnit_determinant, determinant_orthogonalSum, rankOne_determinant,
      one_mul, determinant_neg, determinant_typeE₈RootLattice, mul_one]; exact isUnit_neg_one.pow _,
    (isIndefinite_iff_sigPos_pos_and_sigNeg_pos L).mpr ⟨by omega, by omega⟩,
    fun h ↦ by rw [isEven_orthogonalSum_iff, isEven_rankOne_iff] at h; norm_num at h, hsp, hsn⟩

end LowDimTopology.PachnerWuTrisection
