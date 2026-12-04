module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import Mathlib.LinearAlgebra.Orientation

import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Weyl Vanishing, Oriented Volume Forms, and the Cotton-York Tensor in Dimension Three

Algebraic and manifold conformal curvature theory in low dimensions for symmetric nondegenerate
bilinear forms and pseudo-Riemannian metrics of arbitrary signature `(p, q)`, verified under
standard Lean axioms:

1. **Weyl candidates and dimension-`≤ 3` vanishing**: defines `LinearMap.BilinForm.IsWeylCandidate`
   and proves `eq_zero_of_isWeylCandidate_of_finrank_le_three` via orthogonal diagonalization over
   `ℝ` without signature restrictions.
2. **Oriented metric volume forms and 3D Cotton duality**: defines `orientedVolumeForm`,
   `IsCottonCandidate`, and the left Hodge-type dual `starCottonCandidate`, proving basis
   independence, conformal weight `+1` scaling, symmetry, trace-freeness, injectivity on Cotton
   candidates, and a concrete nontrivial 3D Lorentzian Cotton-candidate witness.
3. **3D manifold Weyl vanishing, Cotton conformal invariance, and the Cotton-York tensor**: proves
   vanishing of `weylTensor` and `weylEndo` in dimension `≤ 3` (`dim ≠ 2`), exact conformal
   invariance of `cottonTensor` in dimension `3`, and constructs `cottonYorkTensor` with symmetry,
   trace-freeness, conformal weight `+1` (`Y_{Θ^2 g} = Θ⁻¹ Y_g`), Cotton-vanishing characterization,
   and Einstein / 3D Minkowski vanishing.

## Main declarations

- `LinearMap.BilinForm.IsWeylCandidate`,
  `LinearMap.BilinForm.eq_zero_of_isWeylCandidate_of_finrank_le_three`.
- `LinearMap.BilinForm.IsCottonCandidate`, `LinearMap.BilinForm.orientedVolumeForm`,
  `LinearMap.BilinForm.orientedVolumeForm_eq_of_orientation_eq`,
  `LinearMap.BilinForm.orientedVolumeForm_ne_zero`,
  `LinearMap.BilinForm.orientedVolumeForm_smul_sq`.
- `LinearMap.BilinForm.starCottonCandidate`,
  `LinearMap.BilinForm.starCottonCandidate_eq_sum_basis`,
  `LinearMap.BilinForm.starCottonCandidate_isSymm`,
  `LinearMap.BilinForm.metricTrace_starCottonCandidate_eq_zero`,
  `LinearMap.BilinForm.starCottonCandidate_smul_sq`,
  `LinearMap.BilinForm.starCottonCandidate_eq_zero_iff`,
  `LinearMap.BilinForm.lorentzian3_cottonCandidate_nontrivial`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.isWeylCandidate_weylTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylTensor_eq_zero_of_finrank_le_three`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylEndo_eq_zero_of_finrank_le_three`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonTensor_conformalScale_of_finrank_eq_three`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isCottonCandidate_cottonTensor_swap`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonYorkTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonYorkTensor_isSymm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.metricTrace_cottonYorkTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonYorkTensor_conformalScale`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonYorkTensor_eq_zero_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsEinstein.cottonYorkTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cottonYorkTensor_minkowskiMetric3`.
-/

public section

open Bundle CovariantDerivative Manifold Set
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace LinearMap.BilinForm

/-! ### 1. Algebraic Orthogonal Helpers and Weyl Vanishing in Dimension `≤ 3` -/

section OrthogonalHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma dualBasis_of_isOrthoᵢ {n : ℕ}
    {B : BilinForm ℝ V} (hnd : B.Nondegenerate) {e : Module.Basis (Fin n) ℝ V} (he : B.IsOrthoᵢ e)
    (i : Fin n) :
    B.dualBasis hnd e i = (B (e i) (e i))⁻¹ • e i := by
  have hne (k : Fin n) : B (e k) (e k) ≠ 0 :=
    LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft he hnd.1 k
  have hfun : (B.dualBasis hnd e : Fin n → V) = fun k ↦ (B (e k) (e k))⁻¹ • e k := by
    refine (dualBasis_eq_iff hnd e _).2 fun k j ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj; simp [inv_mul_cancel₀ (hne k)]
    · have ho : B (e k) (e j) = 0 := he hkj
      rw [ho, mul_zero]; simp [Ne.symm hkj]
  exact congrFun hfun i

private lemma metricTrace_of_isOrthoᵢ [FiniteDimensional ℝ V] {n : ℕ}
    {B : BilinForm ℝ V} (hnd : B.Nondegenerate)
    {e : Module.Basis (Fin n) ℝ V} (he : B.IsOrthoᵢ e) (Q : BilinForm ℝ V) :
    B.metricTrace hnd Q = ∑ i, (B (e i) (e i))⁻¹ * Q (e i) (e i) := by
  rw [B.metricTrace_eq_sum_dualBasis hnd Q e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_of_isOrthoᵢ hnd he i, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma isOrthoᵢ_adjustToOrientation {n : ℕ} [NeZero n]
    {B : BilinForm ℝ V} {e : Module.Basis (Fin n) ℝ V} (he : B.IsOrthoᵢ e)
    (o : Orientation ℝ V (Fin n)) :
    B.IsOrthoᵢ (e.adjustToOrientation o) := by
  intro i j hij
  have ho : B (e i) (e j) = 0 := he hij
  have hi := e.adjustToOrientation_apply_eq_or_eq_neg o i
  have hj := e.adjustToOrientation_apply_eq_or_eq_neg o j
  change B (e.adjustToOrientation o i) (e.adjustToOrientation o j) = 0
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj, ho]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

end OrthogonalHelpers

section WeylCandidate

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A **lowered Weyl candidate** with respect to a nondegenerate bilinear form `B` is a `(0, 4)`
multilinear form with first- and last-pair antisymmetry, the algebraic Bianchi identity, and
vanishing `(1, 4)` `B`-metric trace. -/
structure IsWeylCandidate (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  /-- Antisymmetry in the first pair: `W(u, v, w, z) = -W(v, u, w, z)`. -/
  antisymm_first : ∀ u v w z, W u v w z = -W v u w z
  /-- Antisymmetry in the last pair: `W(u, v, w, z) = -W(u, v, z, w)`. -/
  antisymm_last : ∀ u v w z, W u v w z = -W u v z w
  /-- First algebraic Bianchi identity: `W(u, v, w, z) + W(v, w, u, z) + W(w, u, v, z) = 0`. -/
  cyclic_eq_zero : ∀ u v w z, W u v w z + W v w u z + W w u v z = 0
  /-- Vanishing `(1, 4)` `B`-metric trace: `tr_B((a, d) ↦ W(a, u, v, d)) = 0`. -/
  metricTrace_eq_zero : ∀ u v, B.metricTrace hnd ((W.flip u).flip v) = 0

/-- **Algebraic Weyl vanishing in dimension `≤ 3`**: over `ℝ`, every lowered Weyl candidate with
respect to any symmetric nondegenerate bilinear form of arbitrary signature vanishes identically
whenever `finrank ℝ V ≤ 3`. -/
theorem eq_zero_of_isWeylCandidate_of_finrank_le_three
    {B : BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hW : IsWeylCandidate B hnd W)
    (hdim : Module.finrank ℝ V ≤ 3) : W = 0 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis ⟨hB.eq⟩
  have hdiag1 (u w z : V) : W u u w z = 0 := by linarith [hW.antisymm_first u u w z]
  have hdiag2 (u v w : V) : W u v w w = 0 := by linarith [hW.antisymm_last u v w w]
  have hsym_diag (u v : V) : W v u u v = W u v v u := by
    calc W v u u v = -W u v u v := hW.antisymm_first v u u v
      _ = W u v v u := by rw [hW.antisymm_last u v u v, neg_neg]
  refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
  simp only [LinearMap.zero_apply]
  rcases (show Module.finrank ℝ V = 0 ∨ Module.finrank ℝ V = 1 ∨
      Module.finrank ℝ V = 2 ∨ Module.finrank ℝ V = 3 by omega) with hd | hd | hd | hd
  · exact Fin.elim0 (finCongr hd i)
  · have hij : i = j := (finCongr hd).injective (Subsingleton.elim _ _)
    subst hij; exact hdiag1 ..
  · let e := b.reindex (finCongr hd)
    have he : B.IsOrthoᵢ e := by
      intro p q hpq
      change B (e p) (e q) = 0
      simp only [e, Module.Basis.reindex_apply]
      exact hb ((finCongr hd).symm.injective.ne hpq)
    have hε0 : (B (e 0) (e 0))⁻¹ ≠ 0 :=
      inv_ne_zero (LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft he hnd.1 0)
    have htr1 := hW.metricTrace_eq_zero (e 1) (e 1)
    rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_two] at htr1
    simp only [LinearMap.flip_apply, hdiag1] at htr1
    have hw01 : W (e 0) (e 1) (e 1) (e 0) = 0 :=
      (mul_eq_zero.mp (show (B (e 0) (e 0))⁻¹ * W (e 0) (e 1) (e 1) (e 0) = 0 by linarith))
        |>.resolve_left hε0
    suffices ∀ p q r s : Fin 2, W (e p) (e q) (e r) (e s) = 0 by
      simpa [e] using this (finCongr hd i) (finCongr hd j) (finCongr hd k) (finCongr hd l)
    intro p q r s
    rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
    · exact hdiag1 ..
    · rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
      · exact hdiag2 ..
      · rw [hW.antisymm_last _ _ (e 0) (e 1), hw01, neg_zero]
      · exact hw01
      · exact hdiag2 ..
    · rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
      · exact hdiag2 ..
      · rw [hsym_diag]; exact hw01
      · rw [hW.antisymm_first (e 1) (e 0), hw01, neg_zero]
      · exact hdiag2 ..
    · exact hdiag1 ..
  · let e := b.reindex (finCongr hd)
    have he : B.IsOrthoᵢ e := by
      intro p q hpq
      change B (e p) (e q) = 0
      simp only [e, Module.Basis.reindex_apply]
      exact hb ((finCongr hd).symm.injective.ne hpq)
    have hε (m : Fin 3) : (B (e m) (e m))⁻¹ ≠ 0 :=
      inv_ne_zero (LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft he hnd.1 m)
    have hoff12 : W (e 0) (e 1) (e 2) (e 0) = 0 := by
      have ht := hW.metricTrace_eq_zero (e 1) (e 2)
      rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three] at ht
      simp only [LinearMap.flip_apply, hdiag1, hdiag2, mul_zero, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hε 0)
    have hoff02 : W (e 1) (e 0) (e 2) (e 1) = 0 := by
      have ht := hW.metricTrace_eq_zero (e 0) (e 2)
      rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three] at ht
      simp only [LinearMap.flip_apply, hdiag1, hdiag2, mul_zero, zero_add, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hε 1)
    have hoff01 : W (e 2) (e 0) (e 1) (e 2) = 0 := by
      have ht := hW.metricTrace_eq_zero (e 0) (e 1)
      rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three] at ht
      simp only [LinearMap.flip_apply, hdiag1, hdiag2, mul_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hε 2)
    have htr0 := hW.metricTrace_eq_zero (e 0) (e 0)
    have htr1 := hW.metricTrace_eq_zero (e 1) (e 1)
    have htr2 := hW.metricTrace_eq_zero (e 2) (e 2)
    rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three] at htr0 htr1 htr2
    simp only [LinearMap.flip_apply, hdiag1, mul_zero, zero_add, add_zero] at htr0 htr1 htr2
    rw [hsym_diag (e 0) (e 1), hsym_diag (e 0) (e 2)] at htr0
    rw [hsym_diag (e 1) (e 2)] at htr1
    have hd01 : W (e 0) (e 1) (e 1) (e 0) = 0 := by
      have hlin : 2 * (B (e 0) (e 0))⁻¹ * (B (e 1) (e 1))⁻¹ * W (e 0) (e 1) (e 1) (e 0) = 0 := by
        linear_combination (B (e 0) (e 0))⁻¹ * htr0 + (B (e 1) (e 1))⁻¹ * htr1 -
          (B (e 2) (e 2))⁻¹ * htr2
      exact (mul_eq_zero.mp hlin).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero (hε 0)) (hε 1))
    have hd02 : W (e 0) (e 2) (e 2) (e 0) = 0 := by
      rw [hd01, mul_zero, zero_add] at htr0
      exact (mul_eq_zero.mp htr0).resolve_left (hε 2)
    have hd12 : W (e 1) (e 2) (e 2) (e 1) = 0 := by
      rw [hd01, mul_zero, zero_add] at htr1
      exact (mul_eq_zero.mp htr1).resolve_left (hε 2)
    suffices ∀ p q r s : Fin 3, W (e p) (e q) (e r) (e s) = 0 by
      simpa [e] using this (finCongr hd i) (finCongr hd j) (finCongr hd k) (finCongr hd l)
    have hpair (a c : V) (hac : W a c c a = 0) :
        W a c a c = 0 ∧ W c a c a = 0 ∧ W c a a c = 0 :=
      ⟨by rw [hW.antisymm_last a c a c, hac, neg_zero],
       by rw [hW.antisymm_first c a c a, hac, neg_zero],
       by rw [hsym_diag a c, hac]⟩
    have hoff (a c d : V) (h : W a c d a = 0) :
        W a c a d = 0 ∧ W c a d a = 0 ∧ W c a a d = 0 :=
      ⟨by rw [hW.antisymm_last a c a d, h, neg_zero],
       by rw [hW.antisymm_first c a d a, h, neg_zero],
       by rw [hW.antisymm_first c a a d, hW.antisymm_last a c a d, h]; ring⟩
    obtain ⟨h01a, h01b, h01c⟩ := hpair (e 0) (e 1) hd01
    obtain ⟨h02a, h02b, h02c⟩ := hpair (e 0) (e 2) hd02
    obtain ⟨h12a, h12b, h12c⟩ := hpair (e 1) (e 2) hd12
    have hoff12' : W (e 0) (e 2) (e 1) (e 0) = 0 := by
      have hc := hW.cyclic_eq_zero (e 0) (e 1) (e 2) (e 0)
      have hlast : W (e 1) (e 2) (e 0) (e 0) = 0 := hdiag2 ..
      have hmid : W (e 2) (e 0) (e 1) (e 0) = -W (e 0) (e 2) (e 1) (e 0) :=
        hW.antisymm_first ..
      linarith
    have hoff02' : W (e 1) (e 2) (e 0) (e 1) = 0 := by
      have hc := hW.cyclic_eq_zero (e 1) (e 0) (e 2) (e 1)
      have hlast : W (e 0) (e 2) (e 1) (e 1) = 0 := hdiag2 ..
      have hmid : W (e 2) (e 1) (e 0) (e 1) = -W (e 1) (e 2) (e 0) (e 1) :=
        hW.antisymm_first ..
      linarith
    have hoff01' : W (e 2) (e 1) (e 0) (e 2) = 0 := by
      have hc := hW.cyclic_eq_zero (e 2) (e 0) (e 1) (e 2)
      have hlast : W (e 0) (e 1) (e 2) (e 2) = 0 := hdiag2 ..
      have hmid : W (e 1) (e 2) (e 0) (e 2) = -W (e 2) (e 1) (e 0) (e 2) :=
        hW.antisymm_first ..
      linarith
    obtain ⟨o1a, o1b, o1c⟩ := hoff (e 0) (e 1) (e 2) hoff12
    obtain ⟨o2a, o2b, o2c⟩ := hoff (e 0) (e 2) (e 1) hoff12'
    obtain ⟨o3a, o3b, o3c⟩ := hoff (e 1) (e 0) (e 2) hoff02
    obtain ⟨o4a, o4b, o4c⟩ := hoff (e 1) (e 2) (e 0) hoff02'
    obtain ⟨o5a, o5b, o5c⟩ := hoff (e 2) (e 0) (e 1) hoff01
    obtain ⟨o6a, o6b, o6c⟩ := hoff (e 2) (e 1) (e 0) hoff01'
    intro p q r s
    rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
    · exact hdiag1 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact h01a
      · exact o1a
      · exact hd01
      · exact hdiag2 ..
      · exact o3c
      · exact hoff12
      · exact o3b
      · exact hdiag2 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact o2a
      · exact h02a
      · exact hoff12'
      · exact hdiag2 ..
      · exact o5b
      · exact hd02
      · exact o5c
      · exact hdiag2 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact h01c
      · exact o1c
      · exact h01b
      · exact hdiag2 ..
      · exact o3a
      · exact o1b
      · exact hoff02
      · exact hdiag2 ..
    · exact hdiag1 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact hoff02'
      · exact o6b
      · exact o4a
      · exact hdiag2 ..
      · exact h12a
      · exact o6c
      · exact hd12
      · exact hdiag2 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact o2c
      · exact h02c
      · exact o2b
      · exact hdiag2 ..
      · exact hoff01
      · exact h02b
      · exact o5a
      · exact hdiag2 ..
    · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
      · exact hdiag2 ..
      · exact o4b
      · exact hoff01'
      · exact o4c
      · exact hdiag2 ..
      · exact h12c
      · exact o6a
      · exact h12b
      · exact hdiag2 ..
    · exact hdiag1 ..

end WeylCandidate

/-! ### 2. Oriented Metric Volume Forms and 3D Cotton Duality -/

section OrientedVolumeAndCotton

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The **oriented metric volume form** `vol_{B, o} = √|det B_b| • b.det` on a finite-dimensional
real vector space `V` of dimension `n ≥ 1` equipped with a bilinear form `B` and an orientation `o`.
-/
def orientedVolumeForm {n : ℕ} [NeZero n] (B : BilinForm ℝ V)
    (hdim : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) :
    V [⋀^Fin n]→ₗ[ℝ] ℝ :=
  let b := o.someBasis (by simp [hdim])
  Real.sqrt |(B.toMatrix b).det| • b.det

theorem orientedVolumeForm_def {n : ℕ} [NeZero n] (B : BilinForm ℝ V)
    (hdim : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) :
    orientedVolumeForm B hdim o =
      let b := o.someBasis (by simp [hdim])
      Real.sqrt |(B.toMatrix b).det| • b.det := by rfl

/-- **Basis independence of `orientedVolumeForm`**: in every positively oriented basis `e`
(`e.orientation = o`), `orientedVolumeForm B hdim o = √|det (B.toMatrix e)| • e.det`. -/
theorem orientedVolumeForm_eq_of_orientation_eq {n : ℕ} [NeZero n] (B : BilinForm ℝ V)
    (hdim : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n))
    (e : Module.Basis (Fin n) ℝ V) (he : e.orientation = o) :
    orientedVolumeForm B hdim o = Real.sqrt |(B.toMatrix e).det| • e.det := by
  rw [orientedVolumeForm_def]
  let b := o.someBasis (by simp [hdim])
  have hb_or : b.orientation = o := o.someBasis_orientation (by simp [hdim])
  have hpos_eb : 0 < e.det b := (e.orientation_eq_iff_det_pos b).mp (he.trans hb_or.symm)
  have hprod : e.det b * b.det e = 1 := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]
  have hpos_be : 0 < b.det e := pos_of_mul_pos_right (hprod.symm ▸ one_pos) hpos_eb.le
  have hdetB : (B.toMatrix e).det = (b.det e) ^ 2 * (B.toMatrix b).det := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b e B, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, b.det_apply]
    ring
  have hsqrt : Real.sqrt |(B.toMatrix e).det| = b.det e * Real.sqrt |(B.toMatrix b).det| := by
    rw [hdetB, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
      abs_of_pos hpos_be]
  ext v
  simp only [_root_.smul_apply, smul_eq_mul, hsqrt]
  have hv : b.det v = b.det e * e.det v := by
    rw [b.det_apply, b.det_apply, e.det_apply, ← Matrix.det_mul, b.toMatrix_mul_toMatrix e v]
  rw [hv]; ring

/-- When `B` is nondegenerate, `orientedVolumeForm B hdim o` is nonzero. -/
theorem orientedVolumeForm_ne_zero {n : ℕ} [NeZero n] {B : BilinForm ℝ V}
    (hnd : B.Nondegenerate) (hdim : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) :
    orientedVolumeForm B hdim o ≠ 0 := by
  rw [orientedVolumeForm_def]
  have hdet_ne : (B.toMatrix (o.someBasis (by simp [hdim]))).det ≠ 0 :=
    (B.nondegenerate_iff_det_ne_zero (o.someBasis (by simp [hdim]))).mp hnd
  have hsqrt_ne : Real.sqrt |(B.toMatrix (o.someBasis (by simp [hdim]))).det| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr hdet_ne)).ne'
  intro h0
  have heval := congr($h0 (o.someBasis (by simp [hdim])))
  dsimp only at heval
  rw [_root_.smul_apply, _root_.zero_apply, smul_eq_mul, Module.Basis.det_self, mul_one] at heval
  exact hsqrt_ne heval

/-- Conformal scaling of `orientedVolumeForm`: rescaling `B` by `c ^ 2` (`0 ≤ c`) multiplies the
volume form by `c ^ n`. -/
theorem orientedVolumeForm_smul_sq {n : ℕ} [NeZero n] (B : BilinForm ℝ V)
    (hdim : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) {c : ℝ} (hc : 0 ≤ c) :
    orientedVolumeForm ((c ^ 2) • B) hdim o = (c ^ n) • orientedVolumeForm B hdim o := by
  rw [orientedVolumeForm_def, orientedVolumeForm_def]
  let b := o.someBasis (by simp [hdim])
  have hmat : ((c ^ 2) • B).toMatrix b = (c ^ 2) • B.toMatrix b := map_smul _ _ _
  have hdet : (((c ^ 2) • B).toMatrix b).det = (c ^ n) ^ 2 * (B.toMatrix b).det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    ring
  have hsqrt : Real.sqrt |(((c ^ 2) • B).toMatrix b).det| =
      c ^ n * Real.sqrt |(B.toMatrix b).det| := by
    rw [hdet, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hc n)]
  change Real.sqrt |(((c ^ 2) • B).toMatrix b).det| • b.det =
    (c ^ n) • (Real.sqrt |(B.toMatrix b).det| • b.det)
  rw [hsqrt, smul_smul]

/-- A **Cotton candidate** with respect to a nondegenerate bilinear form `B` is a `(0, 3)`
multilinear form `J` satisfying first-pair antisymmetry, the cyclic third-Bianchi identity, and
vanishing `(2, 3)` `B`-metric trace. -/
structure IsCottonCandidate (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  /-- Antisymmetry in the first two slots: `J(u, v, w) = -J(v, u, w)`. -/
  antisymm_first : ∀ u v w, J u v w = -J v u w
  /-- Cyclic identity: `J(u, v, w) + J(v, w, u) + J(w, u, v) = 0`. -/
  cyclic_eq_zero : ∀ u v w, J u v w + J v w u + J w u v = 0
  /-- Vanishing `B`-metric trace on the last two slots: `tr_B(J u) = 0`. -/
  metricTrace_eq_zero : ∀ u, B.metricTrace hnd (J u) = 0

omit [FiniteDimensional ℝ V] in
private def alternating3ToTrilinear (volForm : V [⋀^Fin 3]→ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let eval0 : (V [⋀^Fin 0]→ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f ![]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.mk₂ ℝ
    (fun u x ↦ eval0.comp ((volForm.curryLeft u).curryLeft x).curryLeft)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

omit [FiniteDimensional ℝ V] in
private lemma alternating3ToTrilinear_apply (volForm : V [⋀^Fin 3]→ₗ[ℝ] ℝ) (u x y : V) :
    alternating3ToTrilinear volForm u x y = volForm ![u, x, y] := by
  simp [alternating3ToTrilinear, AlternatingMap.curryLeft_apply_apply]

/-- The **3D left dual** `(⋆_{B, o} J)(u, v)` of a `(0, 3)` multilinear form `J` on an oriented
3-dimensional real vector space `(V, B, o)`. -/
def starCottonCandidate (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : BilinForm ℝ V :=
  let b := o.someBasis (by simp [hdim])
  let d := B.dualBasis hnd b
  let vol := alternating3ToTrilinear (orientedVolumeForm B hdim o)
  LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3, vol u (d k) (d l) * J (b k) (b l) v)
    (fun u₁ u₂ v ↦ by
      simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun c u v ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [map_smul, smul_eq_mul]
      simp_rw [← mul_assoc _ c _, mul_comm _ c, mul_assoc, ← Finset.mul_sum]; ring)

theorem starCottonCandidate_def (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    starCottonCandidate B hnd hdim o J u v =
      let b := o.someBasis (by simp [hdim])
      let d := B.dualBasis hnd b
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3,
        orientedVolumeForm B hdim o ![u, d k, d l] * J (b k) (b l) v := by
  simp only [starCottonCandidate, LinearMap.mk₂_apply, alternating3ToTrilinear_apply]

/-- **Basis independence of `starCottonCandidate`**: the double contraction against `(d_k, b_k)` and
`(d_l, b_l)` gives the same bilinear form in any finite basis `e` of `V`. -/
theorem starCottonCandidate_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm ℝ V) (hnd : B.Nondegenerate) (hdim : Module.finrank ℝ V = 3)
    (o : Orientation ℝ V (Fin 3)) (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : Module.Basis ι ℝ V) (u v : V) :
    starCottonCandidate B hnd hdim o J u v =
      (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι,
        orientedVolumeForm B hdim o ![u, B.dualBasis hnd e k, B.dualBasis hnd e l] *
          J (e k) (e l) v := by
  rw [starCottonCandidate_def]
  dsimp only
  simp_rw [← alternating3ToTrilinear_apply (orientedVolumeForm B hdim o)]
  congr 1
  have hinner (x₁ x₂ : V) :
      ∑ l : Fin 3, alternating3ToTrilinear (orientedVolumeForm B hdim o) u x₁
          (B.dualBasis hnd (o.someBasis (by simp [hdim])) l) *
          J x₂ (o.someBasis (by simp [hdim]) l) v =
        ∑ l : ι, alternating3ToTrilinear (orientedVolumeForm B hdim o) u x₁
          (B.dualBasis hnd e l) * J x₂ (e l) v := by
    let T : BilinForm ℝ V :=
      (alternating3ToTrilinear (orientedVolumeForm B hdim o) u x₁).smulRight ((J x₂).flip v)
    simpa only [T, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul] using
      (B.metricContract_eq_sum_dualBasis hnd T (o.someBasis (by simp [hdim]))).symm.trans
        (B.metricContract_eq_sum_dualBasis hnd T e)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter (y₁ y₂ : V) :
      ∑ k : Fin 3, alternating3ToTrilinear (orientedVolumeForm B hdim o) u
          (B.dualBasis hnd (o.someBasis (by simp [hdim])) k) y₁ *
          J (o.someBasis (by simp [hdim]) k) y₂ v =
        ∑ k : ι, alternating3ToTrilinear (orientedVolumeForm B hdim o) u
          (B.dualBasis hnd e k) y₁ * J (e k) y₂ v := by
    let T : BilinForm ℝ V :=
      ((alternating3ToTrilinear (orientedVolumeForm B hdim o) u).flip y₁).smulRight
        ((J.flip y₂).flip v)
    simpa only [T, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul] using
      (B.metricContract_eq_sum_dualBasis hnd T (o.someBasis (by simp [hdim]))).symm.trans
        (B.metricContract_eq_sum_dualBasis hnd T e)
  simp_rw [houter]
  exact Finset.sum_comm

/-- **Conformal weight `+1` of `starCottonCandidate`**: for `0 < c`, rescaling `B` to `(c ^ 2) • B`
rescales `starCottonCandidate` by `c⁻¹`. -/
theorem starCottonCandidate_smul_sq (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    {c : ℝ} (hc : 0 < c) (hnd' : ((c ^ 2) • B).Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    starCottonCandidate ((c ^ 2) • B) hnd' hdim o J =
      c⁻¹ • starCottonCandidate B hnd hdim o J := by
  have hc0 : c ≠ 0 := hc.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hdual (k : Fin 3) :
      ((c ^ 2) • B).dualBasis hnd' (o.someBasis (by simp [hdim])) k =
        (c ^ 2)⁻¹ • B.dualBasis hnd (o.someBasis (by simp [hdim])) k := by
    have hf : (((c ^ 2) • B).dualBasis hnd' (o.someBasis (by simp [hdim])) : Fin 3 → V) =
        fun m ↦ (c ^ 2)⁻¹ • B.dualBasis hnd (o.someBasis (by simp [hdim])) m := by
      refine (dualBasis_eq_iff hnd' _ _).2 fun m p ↦ ?_
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, apply_dualBasis_left, inv_mul_cancel_left₀ hc2]
    exact congrFun hf k
  ext u v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    starCottonCandidate_def, starCottonCandidate_def,
    orientedVolumeForm_smul_sq B hdim o hc.le]
  dsimp only
  have hterm (k l : Fin 3) :
      ((c ^ 3) • orientedVolumeForm B hdim o)
          ![u, ((c ^ 2) • B).dualBasis hnd' (o.someBasis (by simp [hdim])) k,
            ((c ^ 2) • B).dualBasis hnd' (o.someBasis (by simp [hdim])) l] =
        c⁻¹ * orientedVolumeForm B hdim o
          ![u, B.dualBasis hnd (o.someBasis (by simp [hdim])) k,
            B.dualBasis hnd (o.someBasis (by simp [hdim])) l] := by
    rw [hdual k, hdual l]
    have hlin : orientedVolumeForm B hdim o
        ![u, (c ^ 2)⁻¹ • B.dualBasis hnd (o.someBasis (by simp [hdim])) k,
          (c ^ 2)⁻¹ • B.dualBasis hnd (o.someBasis (by simp [hdim])) l] =
        (c ^ 2)⁻¹ * (c ^ 2)⁻¹ *
          orientedVolumeForm B hdim o
            ![u, B.dualBasis hnd (o.someBasis (by simp [hdim])) k,
              B.dualBasis hnd (o.someBasis (by simp [hdim])) l] := by
      rw [← alternating3ToTrilinear_apply (orientedVolumeForm B hdim o),
        ← alternating3ToTrilinear_apply (orientedVolumeForm B hdim o)]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [_root_.smul_apply, smul_eq_mul, hlin]
    field_simp
  simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
  ring

section Fin3BasisDetHelpers

omit [FiniteDimensional ℝ V] in
private lemma det_fin3_basis (e : Module.Basis (Fin 3) ℝ V) :
    e.det ![e 0, e 1, e 2] = 1 ∧ e.det ![e 1, e 2, e 0] = 1 ∧ e.det ![e 2, e 0, e 1] = 1 ∧
      e.det ![e 0, e 2, e 1] = -1 ∧ e.det ![e 2, e 1, e 0] = -1 ∧
      e.det ![e 1, e 0, e 2] = -1 := by
  have h012 : e.det ![e 0, e 1, e 2] = 1 := by
    have hv : (![e 0, e 1, e 2] : Fin 3 → V) = e := funext fun m ↦ by fin_cases m <;> rfl
    rw [hv, e.det_self]
  have h021 : e.det ![e 0, e 2, e 1] = -1 := by
    have hsw := e.det.map_swap ![e 0, e 1, e 2] (show (1 : Fin 3) ≠ 2 by decide)
    have hup : (![e 0, e 1, e 2] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![e 0, e 2, e 1] :=
      funext fun m ↦ by fin_cases m <;> rfl
    rw [hup, h012] at hsw; exact hsw
  have h102 : e.det ![e 1, e 0, e 2] = -1 := by
    have hsw := e.det.map_swap ![e 0, e 1, e 2] (show (0 : Fin 3) ≠ 1 by decide)
    have hup : (![e 0, e 1, e 2] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) = ![e 1, e 0, e 2] :=
      funext fun m ↦ by fin_cases m <;> rfl
    rw [hup, h012] at hsw; exact hsw
  have h120 : e.det ![e 1, e 2, e 0] = 1 := by
    have hsw := e.det.map_swap ![e 1, e 0, e 2] (show (1 : Fin 3) ≠ 2 by decide)
    have hup : (![e 1, e 0, e 2] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![e 1, e 2, e 0] :=
      funext fun m ↦ by fin_cases m <;> rfl
    rw [hup, h102, neg_neg] at hsw; exact hsw
  have h210 : e.det ![e 2, e 1, e 0] = -1 := by
    have hsw := e.det.map_swap ![e 0, e 1, e 2] (show (0 : Fin 3) ≠ 2 by decide)
    have hup : (![e 0, e 1, e 2] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = ![e 2, e 1, e 0] :=
      funext fun m ↦ by fin_cases m <;> rfl
    rw [hup, h012] at hsw; exact hsw
  have h201 : e.det ![e 2, e 0, e 1] = 1 := by
    have hsw := e.det.map_swap ![e 2, e 1, e 0] (show (1 : Fin 3) ≠ 2 by decide)
    have hup : (![e 2, e 1, e 0] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![e 2, e 0, e 1] :=
      funext fun m ↦ by fin_cases m <;> rfl
    rw [hup, h210, neg_neg] at hsw; exact hsw
  exact ⟨h012, h120, h201, h021, h210, h102⟩

private lemma exists_ortho_oriented_basis3 {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3)) :
    ∃ e : Module.Basis (Fin 3) ℝ V, B.IsOrthoᵢ e ∧ e.orientation = o := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis ⟨hB.eq⟩
  let e₀ := b₀.reindex (finCongr hdim)
  have he₀ : B.IsOrthoᵢ e₀ := by
    intro p q hpq
    change B (e₀ p) (e₀ q) = 0
    simp only [e₀, Module.Basis.reindex_apply]
    exact hb₀ ((finCongr hdim).symm.injective.ne hpq)
  exact ⟨e₀.adjustToOrientation o, isOrthoᵢ_adjustToOrientation he₀ o,
    e₀.orientation_adjustToOrientation o⟩

private lemma starCottonCandidate_ortho_entries {B : BilinForm ℝ V} (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    (J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {e : Module.Basis (Fin 3) ℝ V}
    (he : B.IsOrthoᵢ e) (he_or : e.orientation = o) (v : V) :
    let s := Real.sqrt |(B.toMatrix e).det|
    starCottonCandidate B hnd hdim o J (e 0) v =
        (1 / 2 : ℝ) * s * (B (e 1) (e 1))⁻¹ * (B (e 2) (e 2))⁻¹ *
          (J (e 1) (e 2) v - J (e 2) (e 1) v) ∧
      starCottonCandidate B hnd hdim o J (e 1) v =
        (1 / 2 : ℝ) * s * (B (e 2) (e 2))⁻¹ * (B (e 0) (e 0))⁻¹ *
          (J (e 2) (e 0) v - J (e 0) (e 2) v) ∧
      starCottonCandidate B hnd hdim o J (e 2) v =
        (1 / 2 : ℝ) * s * (B (e 0) (e 0))⁻¹ * (B (e 1) (e 1))⁻¹ *
          (J (e 0) (e 1) v - J (e 1) (e 0) v) := by
  intro s
  obtain ⟨hd012, hd120, hd201, hd021, hd210, hd102⟩ := det_fin3_basis e
  have hrep01 (x y : V) : e.det ![x, x, y] = 0 :=
    e.det.map_eq_zero_of_eq ![x, x, y] (i := 0) (j := 1) rfl (by decide)
  have hrep02 (x y : V) : e.det ![x, y, x] = 0 :=
    e.det.map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide)
  have hrep12 (x y : V) : e.det ![x, y, y] = 0 :=
    e.det.map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)
  have hlin (u : V) (k l : Fin 3) :
      orientedVolumeForm B hdim o ![u, B.dualBasis hnd e k, B.dualBasis hnd e l] =
        s * (B (e k) (e k))⁻¹ * (B (e l) (e l))⁻¹ * e.det ![u, e k, e l] := by
    rw [orientedVolumeForm_eq_of_orientation_eq B hdim o e he_or, _root_.smul_apply,
      smul_eq_mul, dualBasis_of_isOrthoᵢ hnd he k, dualBasis_of_isOrthoᵢ hnd he l,
      ← alternating3ToTrilinear_apply e.det, ← alternating3ToTrilinear_apply e.det]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [starCottonCandidate_eq_sum_basis B hnd hdim o J e (e 0) v]
    simp only [hlin, Fin.sum_univ_three, hrep01, hrep02, hrep12, hd012, hd021]
    ring
  · rw [starCottonCandidate_eq_sum_basis B hnd hdim o J e (e 1) v]
    simp only [hlin, Fin.sum_univ_three, hrep01, hrep02, hrep12, hd120, hd102]
    ring
  · rw [starCottonCandidate_eq_sum_basis B hnd hdim o J e (e 2) v]
    simp only [hlin, Fin.sum_univ_three, hrep01, hrep02, hrep12, hd201, hd210]
    ring

end Fin3BasisDetHelpers

/-- **Symmetry of `starCottonCandidate`**: if `J` is antisymmetric in its first two slots and has
vanishing `B`-metric trace on its last two slots, then `starCottonCandidate B hnd hdim o J` is a
symmetric bilinear form. -/
theorem starCottonCandidate_isSymm {B : BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    {J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hanti : ∀ u v w, J u v w = -J v u w)
    (htr : ∀ u, B.metricTrace hnd (J u) = 0) :
    (starCottonCandidate B hnd hdim o J).IsSymm := by
  obtain ⟨e, he, he_or⟩ := exists_ortho_oriented_basis3 hB hdim o
  have hdiag (u w : V) : J u u w = 0 := by linarith [hanti u u w]
  have ht0 := htr (e 0); have ht1 := htr (e 1); have ht2 := htr (e 2)
  rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three] at ht0 ht1 ht2
  simp only [hdiag, mul_zero, zero_add, add_zero] at ht0 ht1 ht2
  rw [hanti (e 2) (e 1) (e 1)] at ht2
  rw [hanti (e 1) (e 2) (e 2)] at ht1
  rw [hanti (e 0) (e 2) (e 2)] at ht0
  have hent (v : V) := starCottonCandidate_ortho_entries hnd hdim o J he he_or v
  constructor
  suffices ∀ i j : Fin 3,
      starCottonCandidate B hnd hdim o J (e i) (e j) =
        starCottonCandidate B hnd hdim o J (e j) (e i) by
    intro u v
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
    conv_rhs => rw [← e.sum_repr v, ← e.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [this i j]; ring
  have hsym01 : starCottonCandidate B hnd hdim o J (e 0) (e 1) =
      starCottonCandidate B hnd hdim o J (e 1) (e 0) := by
    rw [(hent (e 1)).1, (hent (e 0)).2.1, hanti (e 2) (e 1) (e 1), hanti (e 0) (e 2) (e 0)]
    linear_combination -Real.sqrt |(B.toMatrix e).det| * (B (e 2) (e 2))⁻¹ * ht2
  have hsym02 : starCottonCandidate B hnd hdim o J (e 0) (e 2) =
      starCottonCandidate B hnd hdim o J (e 2) (e 0) := by
    rw [(hent (e 2)).1, (hent (e 0)).2.2, hanti (e 1) (e 2) (e 2), hanti (e 0) (e 1) (e 0)]
    linear_combination Real.sqrt |(B.toMatrix e).det| * (B (e 1) (e 1))⁻¹ * ht1
  have hsym12 : starCottonCandidate B hnd hdim o J (e 1) (e 2) =
      starCottonCandidate B hnd hdim o J (e 2) (e 1) := by
    rw [(hent (e 2)).2.1, (hent (e 1)).2.2, hanti (e 0) (e 2) (e 2), hanti (e 1) (e 0) (e 1)]
    linear_combination -Real.sqrt |(B.toMatrix e).det| * (B (e 0) (e 0))⁻¹ * ht0
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · rfl
  · exact hsym01
  · exact hsym02
  · exact hsym01.symm
  · rfl
  · exact hsym12
  · exact hsym02.symm
  · exact hsym12.symm
  · rfl

/-- **Trace-freeness of `starCottonCandidate`**: if `J` satisfies the cyclic identity
`J(u, v, w) + J(v, w, u) + J(w, u, v) = 0`, then `starCottonCandidate B hnd hdim o J` has vanishing
`B`-metric trace. -/
theorem metricTrace_starCottonCandidate_eq_zero {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    {J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hcyc : ∀ u v w, J u v w + J v w u + J w u v = 0) :
    B.metricTrace hnd (starCottonCandidate B hnd hdim o J) = 0 := by
  obtain ⟨e, he, he_or⟩ := exists_ortho_oriented_basis3 hB hdim o
  rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three]
  rw [(starCottonCandidate_ortho_entries hnd hdim o J he he_or (e 0)).1,
    (starCottonCandidate_ortho_entries hnd hdim o J he he_or (e 1)).2.1,
    (starCottonCandidate_ortho_entries hnd hdim o J he he_or (e 2)).2.2]
  have hc1 := hcyc (e 0) (e 1) (e 2)
  have hc2 := hcyc (e 1) (e 0) (e 2)
  linear_combination (1 / 2 : ℝ) * Real.sqrt |(B.toMatrix e).det| *
    (B (e 0) (e 0))⁻¹ * (B (e 1) (e 1))⁻¹ * (B (e 2) (e 2))⁻¹ * (hc1 - hc2)

/-- **Injectivity of `starCottonCandidate` on Cotton candidates**: for any Cotton candidate `J`,
`starCottonCandidate B hnd hdim o J = 0` if and only if `J = 0`. -/
theorem starCottonCandidate_eq_zero_iff {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3))
    {J : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hJ : IsCottonCandidate B hnd J) :
    starCottonCandidate B hnd hdim o J = 0 ↔ J = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; ext u v; simp [starCottonCandidate_def]⟩
  obtain ⟨e, he, he_or⟩ := exists_ortho_oriented_basis3 hB hdim o
  have hdet_ne : (B.toMatrix e).det ≠ 0 := (B.nondegenerate_iff_det_ne_zero e).mp hnd
  have hs_ne : Real.sqrt |(B.toMatrix e).det| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr hdet_ne)).ne'
  have hε (m : Fin 3) : (B (e m) (e m))⁻¹ ≠ 0 :=
    inv_ne_zero (LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft he hnd.1 m)
  have h12 (v : V) : J (e 1) (e 2) v = 0 := by
    have hv := congr($h0 (e 0) v)
    rw [(starCottonCandidate_ortho_entries hnd hdim o J he he_or v).1, LinearMap.zero_apply,
      LinearMap.zero_apply, hJ.antisymm_first (e 2) (e 1) v, sub_neg_eq_add, ← two_mul] at hv
    have hc : Real.sqrt |(B.toMatrix e).det| * (B (e 1) (e 1))⁻¹ * (B (e 2) (e 2))⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_ne (hε 1)) (hε 2)
    exact (mul_eq_zero.mp (show (Real.sqrt |(B.toMatrix e).det| * (B (e 1) (e 1))⁻¹ *
      (B (e 2) (e 2))⁻¹) * J (e 1) (e 2) v = 0 by linear_combination hv)).resolve_left hc
  have h20 (v : V) : J (e 2) (e 0) v = 0 := by
    have hv := congr($h0 (e 1) v)
    rw [(starCottonCandidate_ortho_entries hnd hdim o J he he_or v).2.1, LinearMap.zero_apply,
      LinearMap.zero_apply, hJ.antisymm_first (e 0) (e 2) v, sub_neg_eq_add, ← two_mul] at hv
    have hc : Real.sqrt |(B.toMatrix e).det| * (B (e 2) (e 2))⁻¹ * (B (e 0) (e 0))⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_ne (hε 2)) (hε 0)
    exact (mul_eq_zero.mp (show (Real.sqrt |(B.toMatrix e).det| * (B (e 2) (e 2))⁻¹ *
      (B (e 0) (e 0))⁻¹) * J (e 2) (e 0) v = 0 by linear_combination hv)).resolve_left hc
  have h01 (v : V) : J (e 0) (e 1) v = 0 := by
    have hv := congr($h0 (e 2) v)
    rw [(starCottonCandidate_ortho_entries hnd hdim o J he he_or v).2.2, LinearMap.zero_apply,
      LinearMap.zero_apply, hJ.antisymm_first (e 1) (e 0) v, sub_neg_eq_add, ← two_mul] at hv
    have hc : Real.sqrt |(B.toMatrix e).det| * (B (e 0) (e 0))⁻¹ * (B (e 1) (e 1))⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_ne (hε 0)) (hε 1)
    exact (mul_eq_zero.mp (show (Real.sqrt |(B.toMatrix e).det| * (B (e 0) (e 0))⁻¹ *
      (B (e 1) (e 1))⁻¹) * J (e 0) (e 1) v = 0 by linear_combination hv)).resolve_left hc
  refine e.ext fun i ↦ e.ext fun j ↦ e.ext fun k ↦ ?_
  simp only [LinearMap.zero_apply]
  have hdiag (u w : V) : J u u w = 0 := by linarith [hJ.antisymm_first u u w]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact hdiag ..
  · exact h01 (e k)
  · rw [hJ.antisymm_first, h20 (e k), neg_zero]
  · rw [hJ.antisymm_first, h01 (e k), neg_zero]
  · exact hdiag ..
  · exact h12 (e k)
  · exact h20 (e k)
  · rw [hJ.antisymm_first, h12 (e k), neg_zero]
  · exact hdiag ..

/-- **Non-vacuity witness on Lorentzian `ℝ^3` (`diag(-1, 1, 1)`)**: there exists a symmetric
nondegenerate Lorentzian bilinear form `B` on `Fin 3 → ℝ` and an explicit nonzero Cotton candidate
`J` whose left dual `starCottonCandidate` is nonzero, symmetric, and `B`-trace-free. -/
theorem lorentzian3_cottonCandidate_nontrivial :
    ∃ (B : BilinForm ℝ (Fin 3 → ℝ)) (hnd : B.Nondegenerate)
      (J : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ),
      B.IsSymm ∧ IsCottonCandidate B hnd J ∧ J ≠ 0 ∧
        starCottonCandidate B hnd (Module.finrank_fin_fun ℝ)
          (Pi.basisFun ℝ (Fin 3)).orientation J ≠ 0 := by
  let B : BilinForm ℝ (Fin 3 → ℝ) :=
    LinearMap.mk₂ ℝ (fun u v ↦ -u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hB : B.IsSymm := ⟨fun u v ↦ by simp [B]; ring⟩
  let e := Pi.basisFun ℝ (Fin 3)
  have he : B.IsOrthoᵢ e := by
    intro i j hij
    change B (e i) (e j) = 0
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | contradiction | simp [B, e]
  have he_aniso (i : Fin 3) : B (e i) (e i) ≠ 0 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [B, e]
  have hnd : B.Nondegenerate := LinearMap.IsOrthoᵢ.nondegenerate_of_not_isOrtho_basis_self e he
    he_aniso
  let J : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v ↦
        { toFun := fun w ↦ (u 0 * v 1 - u 1 * v 0) * w 1 - (u 0 * v 2 - u 2 * v 0) * w 2
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring })
      (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
      (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
  have hJ : IsCottonCandidate B hnd J :=
    { antisymm_first := fun u v w ↦ by simp [J]; ring
      cyclic_eq_zero := fun u v w ↦ by simp [J]; ring
      metricTrace_eq_zero := fun u ↦ by
        rw [metricTrace_of_isOrthoᵢ hnd he, Fin.sum_univ_three]
        simp [B, J, e] }
  have hJ_ne : J ≠ 0 := by
    intro h0
    have hval := congr($h0 (e 0) (e 1) (e 1))
    simp [J, e] at hval
  refine ⟨B, hnd, J, hB, hJ, hJ_ne, ?_⟩
  exact (starCottonCandidate_eq_zero_iff hB hnd (Module.finrank_fin_fun ℝ) e.orientation hJ).not.mpr
    hJ_ne

@[simp]
theorem isWeylCandidate_zero (B : BilinForm ℝ V) (hnd : B.Nondegenerate) :
    IsWeylCandidate B hnd 0 :=
  ⟨by simp, by simp, by simp, fun u v ↦ by
    have h0 : ((0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ).flip u).flip v = 0 := by ext; rfl
    rw [h0, metricTrace_zero]⟩

@[simp]
theorem isCottonCandidate_zero (B : BilinForm ℝ V) (hnd : B.Nondegenerate) :
    IsCottonCandidate B hnd 0 :=
  ⟨by simp, by simp, fun _ ↦ by rw [LinearMap.zero_apply, metricTrace_zero]⟩

@[simp]
theorem starCottonCandidate_zero (B : BilinForm ℝ V) (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℝ V = 3) (o : Orientation ℝ V (Fin 3)) :
    starCottonCandidate B hnd hdim o 0 = 0 := by
  ext u v
  rw [starCottonCandidate_def]
  simp

end OrientedVolumeAndCotton

end LinearMap.BilinForm

/-! ### 3. Manifold 3D Weyl Vanishing, Cotton Invariance, and the Cotton-York Tensor -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldCottonYork

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Away from dimension `2`, `g.weylTensor cov x` for any torsion-free `g`-compatible smooth
connection `cov` is a `LinearMap.BilinForm.IsWeylCandidate` at `x`. -/
theorem isWeylCandidate_weylTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    LinearMap.BilinForm.IsWeylCandidate (g x).toBilinForm (g.nondegenerate x)
      (g.weylTensor cov x) where
  antisymm_first := g.weylTensor_antisymm_first cov x
  antisymm_last := hcov.weylTensor_antisymm_last x
  cyclic_eq_zero := hcov.weylTensor_cyclic_eq_zero ht x
  metricTrace_eq_zero := g.metricTrace_weylTensor_eq_zero cov x hn

/-- **Manifold Weyl curvature vanishing in dimension `≤ 3` (`dim ≠ 2`)**: for any torsion-free
`g`-compatible smooth connection `cov` on a pseudo-Riemannian manifold with `finrank ℝ E ≤ 3` and
`finrank ℝ E ≠ 2` (in particular when `finrank ℝ E = 3`), the `(0, 4)` Weyl tensor vanishes
identically. -/
theorem weylTensor_eq_zero_of_finrank_le_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E ≤ 3) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g.weylTensor cov x = 0 := by
  have hxdim : Module.finrank ℝ (TangentSpace I x) ≤ 3 := by
    rwa [TauCeti.finrank_tangentSpace]
  have hxn : Module.finrank ℝ (TangentSpace I x) ≠ 2 := by
    rwa [TauCeti.finrank_tangentSpace]
  exact LinearMap.BilinForm.eq_zero_of_isWeylCandidate_of_finrank_le_three (g.symm x)
    (g.nondegenerate x) (g.isWeylCandidate_weylTensor hcov ht x hxn) hxdim

/-- **Manifold `(1, 3)` Weyl endomorphism vanishing in dimension `≤ 3` (`dim ≠ 2`)**. -/
theorem weylEndo_eq_zero_of_finrank_le_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E ≤ 3) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g.weylEndo cov x = 0 :=
  (g.weylEndo_eq_zero_iff_weylTensor_eq_zero cov x).mpr
    (g.weylTensor_eq_zero_of_finrank_le_three hcov ht hdim hn x)

/-- **Exact conformal invariance of the Cotton tensor in dimension `3`**: on a Hausdorff smooth
3-dimensional pseudo-Riemannian manifold, `cottonTensor` is strictly invariant under conformal
rescalings `g₀ ↦ Θ^2 g₀`. -/
theorem cottonTensor_conformalScale_of_finrank_eq_three
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g₀.cottonTensor g₀.leviCivitaConnection x =
      (g₀.conformalScale Θ hΘ hΘ_pos).cottonTensor
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hW : g.weylTensor g.leviCivitaConnection x = 0 :=
    g.weylTensor_eq_zero_of_finrank_le_three hlc.isMetricCompatible hlc.torsion hdim.le
      (by omega) x
  ext a e b
  have hcot := g₀.cottonTensor_conformalScale Θ hΘ hΘ_pos (by omega) x a e b
  dsimp only at hcot
  rw [hcot, hW]
  simp

/-- Away from dimension `2`, the swapped Cotton tensor
`(u, v, w) ↦ g.cottonTensor g.leviCivitaConnection x w v u` is a
`LinearMap.BilinForm.IsCottonCandidate`. -/
theorem isCottonCandidate_cottonTensor_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    LinearMap.BilinForm.IsCottonCandidate (g x).toBilinForm (g.nondegenerate x)
      (LinearMap.mk₂ ℝ
        (fun u v ↦ ((g.cottonTensor g.leviCivitaConnection x).flip v).flip u)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)) := by
  let lc := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine
    { antisymm_first := fun u v w ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.flip_apply]
        exact g.cottonTensor_antisymm_last lc x w v u
      cyclic_eq_zero := fun u v w ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.flip_apply]
        have hc := hlc.isMetricCompatible.cottonTensor_cyclic_eq_zero hlc.torsion x u v w
        rw [g.cottonTensor_antisymm_last lc x w v u, g.cottonTensor_antisymm_last lc x u w v,
          g.cottonTensor_antisymm_last lc x v u w]
        linarith
      metricTrace_eq_zero := fun u ↦ ?_ }
  let B₁ : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ
      (fun v w ↦ lc.derivBilinearTensor
        (fun y ↦ (g.schoutenTensor lc y).toContinuousBilinearMap) x v w u)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let B₂ : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ
      (fun v w ↦ lc.derivBilinearTensor
        (fun y ↦ (g.schoutenTensor lc y).toContinuousBilinearMap) x w u v)
      (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hdiff : LinearMap.mk₂ ℝ
      (fun a b ↦ ((g.cottonTensor lc x).flip b).flip a)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) u = B₁ - B₂ := by
    ext v w
    simp only [LinearMap.mk₂_apply, LinearMap.flip_apply, LinearMap.sub_apply, cottonTensor_apply,
      B₁, B₂]
    have hd1 : g.derivSchoutenTensor lc x w v u = g.derivSchoutenTensor lc x v w u := by
      rw [hlc.isMetricCompatible.derivSchoutenTensor_comm hlc.torsion x w v]
    rw [hd1, g.derivSchoutenTensor_def lc x]
  rw [hdiff, LinearMap.BilinForm.metricTrace_sub]
  have htr1 := PseudoRiemannian.Conformal.mvfderiv_metricTrace hlc.isMetricCompatible
    (B := fun y ↦ (g.schoutenTensor lc y).toContinuousBilinearMap)
    (fun _ _ h₁ h₂ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        g.mdifferentiableAt_schoutenTensor_apply lc h₁ h₂) u
  have htr1' : (g x).toBilinForm.metricTrace (g.nondegenerate x) B₁ =
      mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
        (g.schoutenTensor lc y)) x u := by
    have hfun : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
        ((g.schoutenTensor lc y).toContinuousBilinearMap).toBilinForm) =
        fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (g.schoutenTensor lc y) := by
      funext y; congr 1
    rw [hfun] at htr1
    exact htr1.symm
  have htr2 : (g x).toBilinForm.metricTrace (g.nondegenerate x) B₂ =
      g.divBilin lc (fun y ↦ (g.schoutenTensor lc y).toContinuousBilinearMap) x u :=
    (g.divBilin_def lc (fun y ↦ (g.schoutenTensor lc y).toContinuousBilinearMap) x u).symm
  rw [htr1', htr2,
    hlc.isMetricCompatible.divBilin_schoutenTensor_eq_mvfderiv_metricTrace hlc.torsion hn x u,
    sub_self]

/-- The **Cotton-York tensor** `Y_g(x)` of a smooth 3-dimensional pseudo-Riemannian manifold
`(M, g)` equipped with a pointwise tangent orientation `o_x`, defined as the 3D left dual of
`(λ, μ, ν) ↦ C_g(ν, μ, λ) = (∇_λ P_g)(ν, μ) - (∇_μ P_g)(ν, λ)`. -/
def cottonYorkTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.BilinForm.starCottonCandidate (g x).toBilinForm (g.nondegenerate x)
    (by rw [TauCeti.finrank_tangentSpace, hdim]) (o x)
    (LinearMap.mk₂ ℝ
      (fun u v ↦ ((g.cottonTensor g.leviCivitaConnection x).flip v).flip u)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))

theorem cottonYorkTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M)
    (u v : TangentSpace I x) :
    g.cottonYorkTensor hdim o x u v =
      let hx : Module.finrank ℝ (TangentSpace I x) = 3 := by
        rw [TauCeti.finrank_tangentSpace, hdim]
      let b := (o x).someBasis (by simp [hx])
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3,
        LinearMap.BilinForm.orientedVolumeForm (g x).toBilinForm hx (o x) ![u, d k, d l] *
          g.cottonTensor g.leviCivitaConnection x v (b l) (b k) := by
  rw [cottonYorkTensor, LinearMap.BilinForm.starCottonCandidate_def]
  rfl

/-- **Trace-freeness of `cottonYorkTensor`**: `tr_g(Y_g(x)) = 0` at every point `x`. -/
@[simp]
theorem metricTrace_cottonYorkTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.cottonYorkTensor hdim o x) = 0 := by
  have hcand := g.isCottonCandidate_cottonTensor_swap (by omega) x
  exact LinearMap.BilinForm.metricTrace_starCottonCandidate_eq_zero (g.symm x) (g.nondegenerate x)
    _ (o x) hcand.cyclic_eq_zero

/-- **Symmetry of `cottonYorkTensor`**: `Y_g(x)(u, v) = Y_g(x)(v, u)`. -/
theorem cottonYorkTensor_isSymm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    (g.cottonYorkTensor hdim o x).IsSymm := by
  have hcand := g.isCottonCandidate_cottonTensor_swap (by omega) x
  exact LinearMap.BilinForm.starCottonCandidate_isSymm (g.symm x) (g.nondegenerate x) _ (o x)
    hcand.antisymm_first hcand.metricTrace_eq_zero

/-- **Conformal weight `+1` of `cottonYorkTensor`**: under `g₀ ↦ Θ^2 g₀` on a Hausdorff smooth
3-dimensional pseudo-Riemannian manifold, `Y_{Θ^2 g₀}(x) = Θ(x)⁻¹ • Y_{g₀}(x)`. -/
theorem cottonYorkTensor_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).cottonYorkTensor hdim o x =
      (Θ x)⁻¹ • g₀.cottonYorkTensor hdim o x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  let Jg := LinearMap.mk₂ ℝ
    (fun u v ↦ ((g.cottonTensor g.leviCivitaConnection x).flip v).flip u)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let Jg₀ := LinearMap.mk₂ ℝ
    (fun u v ↦ ((g₀.cottonTensor g₀.leviCivitaConnection x).flip v).flip u)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  have hcot_eq : Jg = Jg₀ := by
    ext u v w
    simp only [Jg, Jg₀, LinearMap.mk₂_apply, LinearMap.flip_apply]
    rw [← g₀.cottonTensor_conformalScale_of_finrank_eq_three Θ hΘ hΘ_pos hdim x]
  have hbilin : (g x).toBilinForm = (Θ x ^ 2) • (g₀ x).toBilinForm := by
    ext u v; simp [g, conformalScale_apply]
  change LinearMap.BilinForm.starCottonCandidate (g x).toBilinForm (g.nondegenerate x) _ (o x) Jg =
    (Θ x)⁻¹ • LinearMap.BilinForm.starCottonCandidate (g₀ x).toBilinForm
      (g₀.nondegenerate x) _ (o x) Jg₀
  have hnd' : ((Θ x ^ 2) • (g₀ x).toBilinForm).Nondegenerate := hbilin ▸ g.nondegenerate x
  have hcongr : LinearMap.BilinForm.starCottonCandidate (g x).toBilinForm (g.nondegenerate x)
      (by rw [TauCeti.finrank_tangentSpace, hdim]) (o x) Jg =
    LinearMap.BilinForm.starCottonCandidate ((Θ x ^ 2) • (g₀ x).toBilinForm) hnd'
      (by rw [TauCeti.finrank_tangentSpace, hdim]) (o x) Jg₀ := by
    rw [hcot_eq]
    congr 1
  rw [hcongr]
  exact LinearMap.BilinForm.starCottonCandidate_smul_sq (g₀ x).toBilinForm (g₀.nondegenerate x)
    (hΘ_pos x) hnd' _ (o x) Jg₀

/-- **Cotton-vanishing characterization of `cottonYorkTensor`**: on a Hausdorff smooth 3-dimensional
pseudo-Riemannian manifold, `Y_g(x) = 0` if and only if `C_g(x) = 0`. -/
theorem cottonYorkTensor_eq_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    g.cottonYorkTensor hdim o x = 0 ↔ g.cottonTensor g.leviCivitaConnection x = 0 := by
  have hcand := g.isCottonCandidate_cottonTensor_swap (by omega) x
  rw [cottonYorkTensor,
    LinearMap.BilinForm.starCottonCandidate_eq_zero_iff (g.symm x) (g.nondegenerate x) _ (o x)
      hcand]
  exact ⟨fun h ↦ by ext u v w; simpa using congr($h w v u),
    fun h ↦ by ext u v w; simp [h]⟩

/-- Every 3-dimensional Einstein pseudo-Riemannian manifold has identically vanishing Cotton-York
tensor. -/
theorem IsEinstein.cottonYorkTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : g.IsEinstein)
    (hdim : Module.finrank ℝ E = 3)
    (o : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 3)) (x : M) :
    g.cottonYorkTensor hdim o x = 0 := by
  ext u v
  rw [LinearMap.zero_apply, LinearMap.zero_apply, cottonYorkTensor_def, hg.cottonTensor_eq_zero x]
  simp

/-- Concrete 3D Lorentzian manifold witness: `cottonYorkTensor` vanishes identically on flat 3D
Minkowski space `minkowskiMetric3`. -/
@[simp]
theorem cottonYorkTensor_minkowskiMetric3
    (o : (x : EuclideanSpace ℝ (Fin 3)) →
      Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.cottonYorkTensor (by simp) o x = 0 :=
  IsEinstein.cottonYorkTensor_eq_zero isEinstein_minkowskiMetric3 (by simp) o x

end ManifoldCottonYork

end TauCeti.Manifold.ContMDiffNondegenerateMetric
