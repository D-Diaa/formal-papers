module

public import PaperLib.LinearAlgebra.BilinearForm.LorentzianIsometry
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Parabolic Lorentzian Dynamics, Stabilizers, and Classification Witnesses

Building on `PaperLib.LinearAlgebra.BilinearForm.LorentzianIsometry`, this module proves:

1. **Quadratic projective attraction**: for a parabolic isometry `f` fixing a nonzero isotropic
   vector `x`, positive scalar multiples of `f ^ m z` converge to `x` whenever `0 < B x z`
   (in particular for every `z` in `B.posConeAt h` when `0 < B h x`).
2. **Virtual abelianity of integral isotropic stabilizers**: every subgroup `G` of integral
   `B`-isometries preserving a nonzero isotropic real ray `ℝ ∙ ((1 : ℝ) ⊗ₜ[ℤ] x)` contains a
   normal finite-index abelian subgroup.
3. **Non-vacuity and sharpness witnesses**: `-id` failing orthochronicity, elliptic rotation and
   loxodromic hyperbolic witnesses, integral parabolic Eichler transvection
   `lorentzParabolicWitness`, and `not_isParabolicLorentz_lorentzForm_one`.

## Main declarations

* `HasHodgeIndexAt.exists_pos_smul_tendsto_of_isParabolicLorentz`,
  `HasHodgeIndexAt.exists_pos_smul_tendsto_of_isParabolicLorentz_of_mem_posConeAt`.
* `orthochronousIsotropicStabilizer`, `mem_orthochronousIsotropicStabilizer_iff`,
  `exists_normal_finiteIndex_comm_isotropicStabilizer_int`.
* `not_isOrthochronousAt_neg_id_lorentzForm`, `isEllipticLorentz_baseChange_lorentzRotationWitness`,
  `isLoxodromicLorentz_baseChange_lorentzHyperbolicWitness`, `lorentzParabolicWitness`,
  `isParabolicLorentz_baseChange_lorentzParabolicWitness`, `not_isParabolicLorentz_lorentzForm_one`.
-/

public section

open scoped TensorProduct
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### Quadratic projective attraction for parabolic isometries -/

section ParabolicAttraction
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma cauchy_schwarz_of_posDef {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : BilinForm ℝ E} (hP : P.IsSymm) (hpos : P.toQuadraticMap.PosDef) (u v : E) :
    P u v ^ 2 ≤ P u u * P v v := by
  by_cases hv : v = 0; · subst hv; simp
  have hvv : 0 < P v v := hpos v hv
  have hnn : 0 ≤ P (P v v • u - P u v • v) (P v v • u - P u v • v) := by
    by_cases hz : P v v • u - P u v • v = 0 <;> [simp [hz]; exact (hpos _ hz).le]
  rw [show P (P v v • u - P u v • v) (P v v • u - P u v • v) =
      P v v * (P v v * P u u - P u v ^ 2) by
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hP.eq v u]; ring] at hnn
  nlinarith [nonneg_of_mul_nonneg_right hnn hvv]

private lemma apply_eq_sum_of_isOrtho {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {P : BilinForm ℝ E} (hP : P.IsSymm) (b : Module.Basis ι ℝ E)
    (hb : P.IsOrthoᵢ b) (u : E) : P u u = ∑ i : ι, (b.repr u i) ^ 2 * P (b i) (b i) := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hP.eq (b j) (b i), hb hj.symm, mul_zero])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; ring

private lemma bilin_pow_right_of_fixed {B : BilinForm ℝ V} {f : V →ₗ[ℝ] V}
    (hf : ∀ u v, B (f u) (f v) = B u v) {x : V} (hfx : f x = x) (z : V) :
    ∀ k : ℕ, B x ((f ^ k) z) = B x z
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ← hfx, hf, hfx]; exact bilin_pow_right_of_fixed hf hfx z k

private lemma eichler_parabolic_normal_form [FiniteDimensional ℝ V] {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) {x w : V} (hxx : B x x = 0) (hww : B w w = 0)
    (hxw : B x w = 1) (hfx : f x = x) :
    let πE := eichlerProj hB hxx hww hxw
    let g := πE.comp (f.comp (B.orthogonal (Submodule.span ℝ {x, w})).subtype)
    ∃ (u v₀ : B.orthogonal (Submodule.span ℝ {x, w})), v₀ ≠ 0 ∧ g v₀ = v₀ ∧
      (∀ e₁ e₂, B (g e₁).1 (g e₂).1 = B e₁.1 e₂.1) ∧
      (∀ (m : ℕ) (z : V),
        πE ((f ^ m) z) = B x z • u + (g ^ m) (πE z - B x z • u) + (m * B x z) • v₀) := by
  intro πE g; let E := B.orthogonal (Submodule.span ℝ {x, w}); let v : E := πE (f w)
  rcases isParabolicLorentz_iff.mp hpar with ⟨hpar_orth, -, hpar_no_tk, -⟩
  have hg_isom : ∀ e₁ e₂ : E, B (g e₁).1 (g e₂).1 = B e₁.1 e₂.1 :=
    (eichlerProj_isometry hB hxx hww hxw hpar_orth.isIsometry one_ne_zero (by simpa using hfx)).2
  have hpi_step : ∀ y : V, πE (f y) = g (πE y) + B x y • v := fun y ↦ by
    conv_lhs => rw [eq_add_eichlerProj hB hxx hww hxw y]
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hfx,
      eichlerProj_left hB hxx hww hxw, smul_zero, zero_add]
    change B x y • v + g (πE y) = g (πE y) + B x y • v; abel
  let T : Module.End ℝ E := 1 - g
  have hdisj : Disjoint (LinearMap.ker T) (LinearMap.range T) :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun e ⟨he0, c, hc⟩ ↦ by
      by_contra he_ne
      have hga : g e = e := (sub_eq_zero.mp (LinearMap.mem_ker.mp he0)).symm
      have h0 : B e.1 e.1 = 0 := by
        rw [show e.1 = c.1 - (g c).1 from (congr_arg Subtype.val hc).symm]
        nth_rw 1 [show c.1 - (g c).1 = e.1 from congr_arg Subtype.val hc]
        rw [map_sub, ← hg_isom e c, hga, sub_self]
      exact (neg_restrict_orthogonal_pair_pos hH hB hxx hww hxw e.1 e.2
        (fun h0' ↦ he_ne (Subtype.ext h0'))).ne h0)
  have hcompl : IsCompl (LinearMap.ker T) (LinearMap.range T) :=
    ⟨hdisj, codisjoint_iff.mpr (sup_comm (LinearMap.range T) (LinearMap.ker T) ▸
      Submodule.eq_top_of_disjoint (LinearMap.range T) (LinearMap.ker T)
        (LinearMap.finrank_range_add_finrank_ker T).ge hdisj.symm)⟩
  obtain ⟨v₀, hv₀_mem, v₁, hv₁_mem, hv_eq⟩ := Submodule.mem_sup.mp
    (by rw [hcompl.sup_eq_top]; trivial : v ∈ LinearMap.ker T ⊔ LinearMap.range T)
  obtain ⟨u, hgu_eq : u - g u = v₁⟩ := LinearMap.mem_range.mp hv₁_mem
  have hgv₀ : g v₀ = v₀ := (sub_eq_zero.mp (LinearMap.mem_ker.mp hv₀_mem)).symm
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
    rw [hv0, zero_add] at hv_eq; let z₀ : V := w + u.1
    have hxz₀ : B x z₀ = 1 := by simp [z₀, hxw, (orth_pair_apply_zero u).1]
    have hxfz₀ : B x (f z₀) = 1 := by rw [← hfx, hpar_orth.isIsometry, hxz₀]
    have hpz₀ : πE z₀ = u := by
      rw [show z₀ = w + u.1 from rfl, map_add, eichlerProj_coe,
        eichlerProj_right hB hxx hww hxw, zero_add]
    have hpfz₀ : πE (f z₀) = πE z₀ := by
      rw [hpi_step, hpz₀, hxz₀, one_smul, ← hv_eq, ← hgu_eq, add_sub_cancel]
    let c₀ : ℝ := B w (f z₀) - B w z₀
    have hfz₀ : f z₀ = z₀ + c₀ • x := by
      have h1 := eq_add_eichlerProj hB hxx hww hxw (f z₀)
      have h2 := eq_add_eichlerProj hB hxx hww hxw z₀
      rw [hpfz₀, hxfz₀, one_smul] at h1; rw [hxz₀, one_smul] at h2
      calc f z₀ = B w (f z₀) • x + w + (πE z₀).1 := h1
        _ = (B w z₀ • x + w + (πE z₀).1) + c₀ • x := by simp only [c₀]; module
        _ = z₀ + c₀ • x := by rw [← h2]
    have hc₀ : c₀ = 0 := by
      have h1 := hpar_orth.isIsometry z₀ z₀; rw [hfz₀] at h1
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hB.eq z₀ x, hxz₀, hxx] at h1; linarith
    rw [hc₀, zero_smul, add_zero] at hfz₀; let k : V := z₀ + (1 - B z₀ z₀ / 2) • x
    exact hpar_no_tk ⟨k, by
      rw [show B k k = 2 by
        simp only [k, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hB.eq z₀ x, hxz₀, hxx]; ring]; norm_num, by simp [k, hfz₀, hfx]⟩
  refine ⟨u, v₀, hv₀_ne, hgv₀, hg_isom, fun m z ↦ ?_⟩
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, hpi_step,
      bilin_pow_right_of_fixed hpar_orth.isIsometry hfx z r, ih]
    simp only [map_add, map_smul, hgv₀, pow_succ', mul_apply_eq_comp]
    rw [show v = v₀ + (u - g u) from by rw [← hv_eq, hgu_eq]]; push_cast; module

private lemma tendsto_inv_sq_mul_of_le {q : ℕ → ℝ} {M K : ℝ} (hK : 0 < K)
    (hq : ∀ m : ℕ, 1 ≤ m → |q m| ≤ (m : ℝ) * M) :
    Filter.Tendsto (fun m : ℕ ↦ (if m = 0 then 1 else (K * (m : ℝ) ^ 2)⁻¹) * q m)
      Filter.atTop (nhds 0) :=
  squeeze_zero_norm' (a := fun m : ℕ ↦ (M / K) / (m : ℝ))
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by
      have hm0 : m ≠ 0 := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hpos := mul_pos hK (pow_pos hm_pos 2)
      simp only [hm0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hpos]
      calc (K * (m : ℝ) ^ 2)⁻¹ * |q m| ≤ (K * (m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (hq m hm) (inv_nonneg.mpr hpos.le)
        _ = M / K / (m : ℝ) := by field_simp [hK.ne', hm_pos.ne']⟩)
    (tendsto_const_div_atTop_nhds_zero_nat _)

private lemma tendsto_bdd_inv_sq {q : ℕ → ℝ} {M K : ℝ} (hK : 0 < K)
    (hq : ∀ m, |q m| ≤ M) :
    Filter.Tendsto (fun m : ℕ ↦ (if m = 0 then 1 else (K * (m : ℝ) ^ 2)⁻¹) * q m)
      Filter.atTop (nhds 0) :=
  tendsto_inv_sq_mul_of_le hK (M := max M 0) fun m hm ↦
    ((hq m).trans (le_max_left M 0)).trans
      (le_mul_of_one_le_left (le_max_right M 0) (by exact_mod_cast hm))

private lemma tendsto_bdd_nat_inv_sq {q : ℕ → ℝ} {M K : ℝ} (hK : 0 < K)
    (hq : ∀ m, |q m| ≤ M) :
    Filter.Tendsto (fun m : ℕ ↦
        (if m = 0 then 1 else (K * (m : ℝ) ^ 2)⁻¹) * ((m : ℝ) * q m))
      Filter.atTop (nhds 0) :=
  tendsto_inv_sq_mul_of_le hK (M := max M 0) fun m _ ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left ((hq m).trans (le_max_left M 0)) (Nat.cast_nonneg m)

/-- **Quadratic projective attraction**: positive multiples of `f ^ m z` converge to `x` when
`0 < B x z`. -/
theorem HasHodgeIndexAt.exists_pos_smul_tendsto_of_isParabolicLorentz
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {f : V →ₗ[ℝ] V} (hpar : B.IsParabolicLorentz h f) {x z : V}
    (hx_ne : x ≠ 0) (hxx : B x x = 0) (hfx : f x = x) (hxz : 0 < B x z) :
    ∃ c : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 < c m) ∧
      Filter.Tendsto (fun m : ℕ ↦ c m • ((f ^ m) z)) Filter.atTop (nhds x) := by
  obtain ⟨w, hww, hxw⟩ := exists_isotropic_partner hH hB hx_ne hxx
  let E := B.orthogonal (Submodule.span ℝ {x, w}); let πE := eichlerProj hB hxx hww hxw
  let g := πE.comp (f.comp E.subtype)
  obtain ⟨u, v₀, hv₀_ne, -, hg_isom, he_form⟩ :=
    eichler_parabolic_normal_form hH hB hpar hxx hww hxw hfx
  let P : BilinForm ℝ E := -B.restrict E
  have hP_symm : P.IsSymm := ⟨fun a b ↦ by simp [P, hB.eq a.1 b.1]⟩
  have hP_pos : P.toQuadraticMap.PosDef := fun e he ↦ by
    simpa [P] using neg_restrict_orthogonal_pair_pos hH hB hxx hww hxw e.1 e.2
      (fun h0 ↦ he (Subtype.ext h0))
  have hP_nn : ∀ e : E, 0 ≤ P e e := fun e ↦ by
    by_cases h0 : e = 0 <;> [simp [h0]; exact (hP_pos e h0).le]
  have hP_g : ∀ (m : ℕ) (e : E), P ((g ^ m) e) ((g ^ m) e) = P e e := fun m e ↦ by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp]; exact (congr_arg Neg.neg (hg_isom _ _)).trans ih
  let b₀ := B x z; have hb₀_ne : b₀ ≠ 0 := hxz.ne'
  let r : ℕ → E := fun m ↦ b₀ • u + (g ^ m) (πE z - b₀ • u)
  let C_r : ℝ := 2 * P (b₀ • u) (b₀ • u) + 2 * P (πE z - b₀ • u) (πE z - b₀ • u)
  have hP_r_bd : ∀ m : ℕ, P (r m) (r m) ≤ C_r := fun m ↦ by
    let α := b₀ • u; let β := (g ^ m) (πE z - b₀ • u)
    linarith [hP_nn (α - β), hP_g m (πE z - b₀ • u),
      (show P (α + β) (α + β) + P (α - β) (α - β) = 2 * P α α + 2 * P β β by
        simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hP_symm.eq β α]
        ring)]
  have hP_v₀_pos : 0 < P v₀ v₀ := hP_pos v₀ hv₀_ne
  let K : ℝ := P v₀ v₀ * b₀ / 2
  have hK_pos : 0 < K := div_pos (mul_pos hP_v₀_pos hxz) (by norm_num)
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 1 else (K * (m : ℝ) ^ 2)⁻¹
  refine ⟨c, fun m hm ↦ ?_, ?_⟩
  · have hm0 : m ≠ 0 := by omega
    simp only [c, hm0, ↓reduceIte, inv_pos]
    exact mul_pos hK_pos (pow_pos (Nat.cast_pos.mpr hm) 2)
  have hpar_isom : ∀ u v, B (f u) (f v) = B u v := (isParabolicLorentz_iff.mp hpar).1.isIsometry
  have hfz_pow : ∀ m : ℕ, B ((f ^ m) z) ((f ^ m) z) = B z z := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, hpar_isom, ih]
  let a : ℕ → ℝ := fun m ↦ B w ((f ^ m) z); let e : ℕ → E := fun m ↦ πE ((f ^ m) z)
  have hdecomp : ∀ m : ℕ, (f ^ m) z = a m • x + b₀ • w + (e m).1 := fun m ↦ by
    dsimp [a, e, b₀]
    rw [← bilin_pow_right_of_fixed hpar_isom hfx z m]
    exact eq_add_eichlerProj hB hxx hww hxw ((f ^ m) z)
  have ha_eq : ∀ m : ℕ, a m = (B z z + P (e m) (e m)) / (2 * b₀) := fun m ↦ by
    have h1 := (hfz_pow m).symm; conv_rhs at h1 => rw [hdecomp m]
    have h2 : B (a m • x + b₀ • w + (e m).1) (a m • x + b₀ • w + (e m).1) =
        2 * b₀ * a m - P (e m) (e m) := by
      change _ = 2 * b₀ * a m - (-B (e m).1 (e m).1)
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hxx, hww, hB.eq w x, hxw, (orth_pair_apply_zero (e m)).1, (orth_pair_apply_zero (e m)).2,
        hB.eq (e m).1 x, hB.eq (e m).1 w]; ring
    rw [h2] at h1; exact (eq_div_iff (by linarith : 2 * b₀ ≠ 0)).mpr (by linarith)
  have hc_a_tendsto : Filter.Tendsto (fun m : ℕ ↦ c m * a m) Filter.atTop (nhds 1) := by
    have ht1 := tendsto_bdd_inv_sq hK_pos (q := fun m ↦ (B z z + P (r m) (r m)) / (2 * b₀))
      (M := (|B z z| + C_r) / (2 * b₀)) fun m ↦ by
        have h2b : 0 < 2 * b₀ := by linarith
        rw [abs_div, abs_of_pos h2b]
        exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
          (add_le_add le_rfl (by rw [abs_of_nonneg (hP_nn (r m))]; exact hP_r_bd m))) h2b.le
    have ht2 := tendsto_bdd_nat_inv_sq hK_pos (q := fun m ↦ P (r m) v₀)
      (M := Real.sqrt (C_r * P v₀ v₀)) fun m ↦ by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((cauchy_schwarz_of_posDef hP_symm hP_pos (r m) v₀).trans
          (mul_le_mul_of_nonneg_right (hP_r_bd m) hP_v₀_pos.le))
    have hsum : Filter.Tendsto (fun m : ℕ ↦ 1 + c m * ((B z z + P (r m) (r m)) / (2 * b₀)) +
        c m * ((m : ℝ) * P (r m) v₀)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add ht1).add ht2
    refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm0 : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hPe : P (e m) (e m) = P (r m) (r m) + 2 * (m * b₀) * P (r m) v₀ +
        (m * b₀) ^ 2 * P v₀ v₀ := by
      rw [show e m = r m + (m * b₀) • v₀ from he_form m z]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hP_symm.eq v₀ (r m)]; ring
    simp only [c, hm0, ↓reduceIte, ha_eq m, hPe, K]
    field_simp [hK_pos.ne', hm_pos.ne', hb₀_ne, hP_v₀_pos.ne']; ring
  have hc_r_tendsto : Filter.Tendsto (fun m : ℕ ↦ c m • (r m).1) Filter.atTop (nhds 0) := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    obtain ⟨b_E, hb_E⟩ :=
      LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hP_symm)
    rw [show (fun m : ℕ ↦ c m • (r m).1) = fun m : ℕ ↦
        ∑ i : Fin (Module.finrank ℝ E), (c m * b_E.repr (r m) i) • (b_E i).1 by
      ext m; conv_lhs => rw [← b_E.sum_repr (r m)]
      rw [Submodule.coe_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Submodule.coe_smul, smul_smul],
      show (0 : V) = ∑ _i : Fin (Module.finrank ℝ E), (0 : V) from by simp]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hsc := tendsto_bdd_inv_sq hK_pos (q := fun m ↦ b_E.repr (r m) i)
      (M := Real.sqrt (C_r / P (b_E i) (b_E i))) fun m ↦ by
        have hle := Finset.single_le_sum (f := fun j ↦ (b_E.repr (r m) j) ^ 2 * P (b_E j) (b_E j))
          (fun j _ ↦ mul_nonneg (sq_nonneg _) (hP_nn _)) (Finset.mem_univ i)
        rw [← apply_eq_sum_of_isOrtho hP_symm b_E hb_E (r m)] at hle
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((le_div_iff₀ (hP_pos _ (b_E.ne_zero i))).mpr
          (hle.trans (hP_r_bd m)))
    simpa only [zero_smul] using hsc.smul (tendsto_const_nhds (x := (b_E i).1))
  rw [show (fun m : ℕ ↦ c m • ((f ^ m) z)) = fun m : ℕ ↦
      (c m * a m) • x + (c m * b₀) • w + (c m • (r m).1 + (c m * (m * b₀)) • v₀.1) by
    ext m; rw [hdecomp m, show e m = r m + (m * b₀) • v₀ from he_form m z,
      Submodule.coe_add, Submodule.coe_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul]]
  have hb_t : Filter.Tendsto (fun m : ℕ ↦ c m * b₀) Filter.atTop (nhds 0) :=
    tendsto_bdd_inv_sq hK_pos fun _ ↦ le_rfl
  have hm_t : Filter.Tendsto (fun m : ℕ ↦ c m * (m * b₀)) Filter.atTop (nhds 0) :=
    tendsto_bdd_nat_inv_sq hK_pos fun _ ↦ le_rfl
  simpa only [one_smul, zero_smul, add_zero] using
    ((hc_a_tendsto.smul (tendsto_const_nhds (x := x))).add
      (hb_t.smul (tendsto_const_nhds (x := w)))).add
      (hc_r_tendsto.add (hm_t.smul (tendsto_const_nhds (x := v₀.1))))

/-- Projective attraction of `f ^ m z` to `x` for any `z ∈ B.posConeAt h`. -/
theorem HasHodgeIndexAt.exists_pos_smul_tendsto_of_isParabolicLorentz_of_mem_posConeAt
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {f : V →ₗ[ℝ] V} (hpar : B.IsParabolicLorentz h f) {x z : V} (hx_ne : x ≠ 0)
    (hxx : B x x = 0) (hhx : 0 < B h x) (hfx : f x = x) (hz : z ∈ B.posConeAt h) :
    ∃ c : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 < c m) ∧
      Filter.Tendsto (fun m : ℕ ↦ c m • ((f ^ m) z)) Filter.atTop (nhds x) :=
  hH.exists_pos_smul_tendsto_of_isParabolicLorentz hB hpar hx_ne hxx hfx
    (hB.eq x z ▸ pairing_pos_of_mem_posConeAt_of_isotropic hH hB hz hxx hhx)

end ParabolicAttraction

/-! ### Integral isotropic stabilizers -/

section IsotropicStabilizer

/-- Subgroup of orthochronous `B`-isometries preserving the real ray `ℝ ∙ x`. -/
def orthochronousIsotropicStabilizer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (x : V) : Subgroup B.isometryGroup where
  carrier := {g | B.IsOrthochronousAt h (g : V ≃ₗ[ℝ] V).toLinearMap ∧
    (g : V ≃ₗ[ℝ] V) x ∈ Submodule.span ℝ {x}}
  one_mem' := ⟨isOrthochronousAt_id hH.self_pos, Submodule.mem_span_singleton_self x⟩
  mul_mem' {a b} ha hb := ⟨ha.1.comp hH hB hb.1, by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb.2
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp ha.2
    exact Submodule.mem_span_singleton.mpr ⟨c * d, by
      change (c * d) • x = (a : V ≃ₗ[ℝ] V) ((b : V ≃ₗ[ℝ] V) x)
      rw [mul_smul, hd, ← map_smul, hc]⟩⟩
  inv_mem' {a} ha := ⟨ha.1.symm_linearEquiv hB, by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha.2
    by_cases hx0 : x = 0; · simp [hx0]
    have hc0 : c ≠ 0 := fun h0 ↦ hx0 <| (a : V ≃ₗ[ℝ] V).injective <| by simp [← hc, h0]
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by
      let ae : V ≃ₗ[ℝ] V := a
      exact ae.injective (by
        change ae (c⁻¹ • x) = ae (ae.symm x)
        rw [LinearEquiv.apply_symm_apply, map_smul, ← hc, inv_smul_smul₀ hc0])⟩⟩

@[simp, grind =] theorem mem_orthochronousIsotropicStabilizer_iff {V : Type*} [AddCommGroup V]
    [Module ℝ V] {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {x : V} {g : B.isometryGroup} :
    g ∈ B.orthochronousIsotropicStabilizer hH hB x ↔
      B.IsOrthochronousAt h (g : V ≃ₗ[ℝ] V).toLinearMap ∧
        (g : V ≃ₗ[ℝ] V) x ∈ Submodule.span ℝ {x} := Iff.rfl

private lemma span_range_e₀_eq_top {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    {x m₀ : M} (hm₀ : B x m₀ ≠ 0) {w : ℝ ⊗[ℤ] M} (hxx : B x x = 0) (hww : B.baseChange ℝ w w = 0)
    (hxw : B.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] x) w = 1) :
    let BR := B.baseChange ℝ
    let xR : ℝ ⊗[ℤ] M := (1 : ℝ) ⊗ₜ[ℤ] x
    let hxR_iso : BR xR xR = 0 := by simp [BR, xR, baseChange_tmul, hxx]
    let hBR : BR.IsSymm := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
    let πE := eichlerProj hBR hxR_iso hww hxw
    let b := Module.Free.chooseBasis ℤ M
    let u : Module.Free.ChooseBasisIndex ℤ M → M := fun i ↦ B x m₀ • b i - B x (b i) • m₀
    Submodule.span ℝ (Set.range fun i ↦ πE ((1 : ℝ) ⊗ₜ[ℤ] u i)) = ⊤ := by
  intro BR xR hxR_iso hBR πE b u
  let E := BR.orthogonal (Submodule.span ℝ {xR, w})
  let e₀ : Module.Free.ChooseBasisIndex ℤ M → E := fun i ↦ πE ((1 : ℝ) ⊗ₜ[ℤ] u i)
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range e₀)
  let F : E →ₗ[ℝ] (E ⧸ S) := S.mkQ
  have hF : ∀ i, F (e₀ i) = 0 := fun i ↦
    Submodule.Quotient.mk_eq_zero S |>.mpr (Submodule.subset_span ⟨i, rfl⟩)
  have hbi : ∀ i, (B x m₀ : ℝ) • F (πE ((1 : ℝ) ⊗ₜ[ℤ] b i)) =
      (B x (b i) : ℝ) • F (πE ((1 : ℝ) ⊗ₜ[ℤ] m₀)) := fun i ↦ by
    have hi := hF i
    dsimp only [e₀, u] at hi
    rw [TensorProduct.tmul_sub, map_sub, map_sub, sub_eq_zero] at hi
    have hsmul : ∀ (k : ℤ) (v : M), (1 : ℝ) ⊗ₜ[ℤ] (k • v) = (k : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] v) :=
      fun k v ↦ (map_zsmul (TensorProduct.mk ℤ ℝ M 1) k v).trans
        (Int.cast_smul_eq_zsmul ℝ k _).symm
    simpa only [hsmul, map_smul] using hi
  let L : (ℝ ⊗[ℤ] M) →ₗ[ℝ] (E ⧸ S) :=
    (B x m₀ : ℝ) • F.comp πE - (BR xR).smulRight (F (πE ((1 : ℝ) ⊗ₜ[ℤ] m₀)))
  have hL : L = 0 := LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun r m ↦ by
    let Lr : M →ₗ[ℤ] (E ⧸ S) := (L.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℝ M r)
    have hLr : Lr = 0 := b.ext fun i ↦ by
      change L (r ⊗ₜ[ℤ] b i) = 0
      rw [show r ⊗ₜ[ℤ] b i = r • ((1 : ℝ) ⊗ₜ[ℤ] b i) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      have hbx : BR xR ((1 : ℝ) ⊗ₜ[ℤ] b i) = (B x (b i) : ℝ) := by
        simp [BR, xR, baseChange_tmul, Algebra.smul_def]
      simp [L, hbx, hbi i, sub_self]
    exact LinearMap.congr_fun hLr m
  have hF0 : F = 0 := LinearMap.ext fun e ↦ by
    have hev := LinearMap.congr_fun hL e.1
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, LinearMap.zero_apply] at hev
    rw [eichlerProj_coe hBR hxR_iso hww hxw e,
      show BR xR e.1 = 0 from (orth_pair_apply_zero e).1, zero_smul, sub_zero] at hev
    rw [LinearMap.zero_apply]
    exact (smul_eq_zero.mp hev).resolve_left (Int.cast_ne_zero.mpr hm₀)
  exact eq_top_iff.mpr fun e _ ↦ Submodule.Quotient.mk_eq_zero S |>.mp
    (LinearMap.congr_fun hF0 e)

/-- Integral subgroups stabilizing a nonzero isotropic ray are virtually abelian. -/
theorem exists_normal_finiteIndex_comm_isotropicStabilizer_int {M : Type*} [AddCommGroup M]
    [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h) {x : M} (hx_ne : x ≠ 0)
    (hxx : B x x = 0) (G : Subgroup B.isometryGroup)
    (hG : ∀ g ∈ G, ((g : M ≃ₗ[ℤ] M).toLinearMap.baseChange ℝ)
      ((1 : ℝ) ⊗ₜ[ℤ] x) ∈ Submodule.span ℝ {(1 : ℝ) ⊗ₜ[ℤ] x}) :
    ∃ A : Subgroup G, A.Normal ∧ A.FiniteIndex ∧ ∀ a b : A, a * b = b * a := by
  classical
  have hsep := separatingLeft_int_of_hasHodgeIndexAt hB hH
  have hBR : (B.baseChange ℝ).IsSymm := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
  let BR := B.baseChange ℝ; let xR : ℝ ⊗[ℤ] M := (1 : ℝ) ⊗ₜ[ℤ] x
  have hxR_ne : xR ≠ 0 := fun h0 ↦ hx_ne (tmul_one_int_injective hsep (by simpa [xR] using h0))
  have hxR_iso : BR xR xR = 0 := by simp [BR, xR, baseChange_tmul, hxx]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M, B x m₀ ≠ 0 := by
    by_contra! h0; exact hx_ne (hsep x h0)
  let baseHom : Module.End ℤ M →* Module.End ℝ (ℝ ⊗[ℤ] M) :=
    { toFun := LinearMap.baseChange ℝ
      map_one' := LinearMap.baseChange_one _ _
      map_mul' := fun _ _ ↦ LinearMap.baseChange_mul _ _ }
  let ρ : G →* Module.End ℝ (ℝ ⊗[ℤ] M) := baseHom.comp
    { toFun g := (g.1 : M ≃ₗ[ℤ] M).toLinearMap, map_one' := rfl, map_mul' _ _ := rfl }
  have hρ_isom : ∀ (g : G) (u v : ℝ ⊗[ℤ] M), BR (ρ g u) (ρ g v) = BR u v := fun g ↦
    LinearMap.BilinForm.baseChange_baseChange_baseChange (mem_isometryGroup_iff.mp g.1.2)
  have hnorm_le : ∀ (g : G) (c : ℝ), ρ g xR = c • xR → |c| ≤ 1 := fun g c hgc ↦ by
    have hpow : ∀ k : ℕ, (ρ g ^ k) xR = (c ^ k) • xR := fun k ↦ by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hgc, smul_smul, pow_succ', mul_comm c]
    by_contra! hgt
    have hbnd : 0 < 1 + |(B x m₀ : ℝ)| := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hbnd) (inv_lt_one_of_one_lt₀ hgt)
    rw [inv_pow, inv_lt_inv₀ (pow_pos (by linarith) k) hbnd] at hk
    let zk : M := (((g ^ k).1 : B.isometryGroup) : M ≃ₗ[ℤ] M) m₀
    have hzk_eq : c ^ k * (B x zk : ℝ) = (B x m₀ : ℝ) := by
      have h1 := hρ_isom (g ^ k) xR ((1 : ℝ) ⊗ₜ[ℤ] m₀)
      have h2 : (ρ g ^ k) ((1 : ℝ) ⊗ₜ[ℤ] m₀) = (1 : ℝ) ⊗ₜ[ℤ] zk := by
        rw [← map_pow]; rfl
      rw [map_pow, hpow k, h2] at h1
      simpa [BR, xR, baseChange_tmul, Algebra.smul_def] using h1
    have hzk_ne : B x zk ≠ 0 := fun h0 ↦ hm₀ <| Int.cast_injective <| by
      rw [h0, Int.cast_zero, mul_zero] at hzk_eq
      exact hzk_eq.symm.trans Int.cast_zero.symm
    have h1le : (1 : ℝ) ≤ |(B x zk : ℝ)| := by exact_mod_cast Int.one_le_abs hzk_ne
    linarith [hk, calc |c| ^ k = |c| ^ k * 1 := (mul_one _).symm
      _ ≤ |c| ^ k * |(B x zk : ℝ)| := mul_le_mul_of_nonneg_left h1le (by positivity)
      _ = |(B x m₀ : ℝ)| := by rw [← abs_pow, ← abs_mul, hzk_eq]]
  have hpm : ∀ g : G, (g.1 : M ≃ₗ[ℤ] M) x = x ∨ (g.1 : M ≃ₗ[ℤ] M) x = -x :=
    fun g ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hG g.1 g.2)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hG g⁻¹.1 g⁻¹.2)
      have hgc : ρ g xR = c • xR := hc.symm
      have hg_inv : ρ g⁻¹ xR = d • xR := hd.symm
      have hcd1 : d * c = 1 := by
        have h1 : (d * c) • xR = (1 : ℝ) • xR := by
          calc (d * c) • xR = (c * d) • xR := by rw [mul_comm]
            _ = c • (d • xR) := mul_smul c d xR
            _ = c • (ρ g⁻¹ xR) := by rw [hg_inv]
            _ = ρ g⁻¹ (c • xR) := (map_smul (ρ g⁻¹) c xR).symm
            _ = ρ g⁻¹ (ρ g xR) := by rw [hgc]
            _ = (ρ (g⁻¹ * g)) xR := by rw [map_mul]; rfl
            _ = (1 : ℝ) • xR := by rw [inv_mul_cancel, map_one, one_apply_eq_self, one_smul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right
          hxR_ne)
      have habs1 : |c| = 1 := le_antisymm (hnorm_le g c hgc) <| by
        nlinarith [hnorm_le g⁻¹ d hg_inv, show |d| * |c| = 1 by rw [← abs_mul, hcd1, abs_one],
          abs_nonneg c, abs_nonneg d]
      have hgc' : (1 : ℝ) ⊗ₜ[ℤ] ((g.1 : M ≃ₗ[ℤ] M) x) = c • ((1 : ℝ) ⊗ₜ[ℤ] x) := by
        change (1 : ℝ) ⊗ₜ[ℤ] ((g.1 : M ≃ₗ[ℤ] M).toLinearMap x) = c • ((1 : ℝ) ⊗ₜ[ℤ] x)
        rw [← LinearMap.baseChange_tmul]; exact hgc
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with rfl | rfl
      · exact Or.inl <| tmul_one_int_injective hsep <| by simpa using hgc'
      · exact Or.inr <| tmul_one_int_injective hsep <| by
          simpa [TensorProduct.tmul_neg] using hgc'
  have hneg_ne : -x ≠ x := fun h0 ↦ hm₀ <| by
    have := congr_arg (fun v ↦ B v m₀) h0; simp at this; omega
  let sgn : G → ℤˣ := fun g ↦ if (g.1 : M ≃ₗ[ℤ] M) x = x then 1 else -1
  have hsgn_eq : ∀ g : G, (g.1 : M ≃ₗ[ℤ] M) x = (sgn g : ℤ) • x := fun g ↦ by
    dsimp [sgn]; rcases hpm g with h | h <;> simp [h, hneg_ne]
  have hsgn_inj : ∀ u₁ u₂ : ℤˣ, (u₁ : ℤ) • x = (u₂ : ℤ) • x → u₁ = u₂ :=
    fun u₁ u₂ hu ↦ Units.ext <| mul_right_cancel₀ hm₀ <| by
      simpa only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id] using
        congr_arg (fun v ↦ B v m₀) hu
  let ε : G →* ℤˣ :=
    { toFun := sgn
      map_one' := hsgn_inj _ _ (by simpa using (hsgn_eq 1).symm)
      map_mul' a b := hsgn_inj _ _ <| (hsgn_eq (a * b)).symm.trans <| by
        change (a.1 : M ≃ₗ[ℤ] M) ((b.1 : M ≃ₗ[ℤ] M) x) = _
        rw [hsgn_eq b, map_zsmul, hsgn_eq a, smul_smul, mul_comm, Units.val_mul] }
  have hρ_xR : ∀ g : G, ρ g xR = ((ε g : ℤ) : ℝ) • xR := fun g ↦ by
    change (1 : ℝ) ⊗ₜ[ℤ] ((g.1 : M ≃ₗ[ℤ] M) x) = ((ε g : ℤ) : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] x)
    rw [hsgn_eq g]
    exact (map_zsmul (TensorProduct.mk ℤ ℝ M 1) (sgn g : ℤ) x).trans
      (Int.cast_smul_eq_zsmul ℝ (sgn g : ℤ) _).symm
  have hε_ne : ∀ g : G, ((ε g : ℤ) : ℝ) ≠ 0 :=
    fun g ↦ Int.cast_ne_zero.mpr (Units.ne_zero (ε g))
  obtain ⟨w, hww, hxw⟩ := exists_isotropic_partner hH hBR hxR_ne hxR_iso
  let E := BR.orthogonal (Submodule.span ℝ {xR, w}); let πE := eichlerProj hBR hxR_iso hww hxw
  have ht_prop := fun g : G ↦ eichlerProj_isometry hBR hxR_iso hww hxw (hρ_isom g) (hε_ne g)
    (hρ_xR g)
  let tFun : G → Module.End ℝ E := fun g ↦ πE.comp ((ρ g).comp E.subtype)
  let tMap : G →* Module.End ℝ E :=
    { toFun := tFun
      map_one' := LinearMap.ext fun e ↦ by
        dsimp [tFun]; rw [map_one, one_apply_eq_self, eichlerProj_coe, one_apply_eq_self]
      map_mul' a b := LinearMap.ext fun e ↦ by
        dsimp [tFun]; rw [map_mul, mul_apply_eq_comp]
        change πE (ρ a (ρ b e.1)) = πE (ρ a (πE (ρ b e.1)).1)
        conv_lhs =>
          rw [show ρ b e.1 = (πE (ρ b e.1)).1 + BR w (ρ b e.1) • xR by
              rw [((ht_prop b).1 e).2]; abel,
            map_add, map_smul, hρ_xR a, map_add, map_smul, map_smul,
            eichlerProj_left hBR hxR_iso hww hxw, smul_zero, smul_zero, add_zero] }
  let tUnits : G →* (Module.End ℝ E)ˣ :=
    { toFun g := ⟨tMap g, tMap g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := Units.ext (map_one tMap)
      map_mul' _ _ := Units.ext (map_mul tMap _ _) }
  let Phi : G →* ℤˣ × (Module.End ℝ E)ˣ := MonoidHom.prod ε tUnits
  let P : BilinForm ℝ E := -BR.restrict E
  have hP_symm : P.IsSymm := ⟨fun a b ↦ congr_arg Neg.neg (hBR.eq a.1 b.1)⟩
  have hP_pos : P.toQuadraticMap.PosDef := fun e he ↦ by
    simpa [P] using neg_restrict_orthogonal_pair_pos hH hBR hxR_iso hww hxw e.1 e.2
      (fun h0 ↦ he (Subtype.ext h0))
  have hP_nn : ∀ e : E, 0 ≤ P e e := fun e ↦ by
    by_cases h0 : e = 0 <;> [simp [h0]; exact (hP_pos e h0).le]
  have ht_isom : ∀ (g : G) (e₁ e₂ : E), P (tMap g e₁) (tMap g e₂) = P e₁ e₂ :=
    fun g e₁ e₂ ↦ congr_arg Neg.neg ((ht_prop g).2 e₁ e₂)
  let b := Module.Free.chooseBasis ℤ M; let ι := Module.Free.ChooseBasisIndex ℤ M
  let d₀ : ℤ := B x m₀; let u : ι → M := fun i ↦ d₀ • b i - B x (b i) • m₀
  have hxu : ∀ i : ι, B x (u i) = 0 := fun i ↦ by
    simp only [u, d₀, map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id]; ring
  let e₀ : ι → E := fun i ↦ πE ((1 : ℝ) ⊗ₜ[ℤ] u i)
  have hspan : Submodule.span ℝ (Set.range e₀) = ⊤ :=
    span_range_e₀_eq_top hB hm₀ hxx hww hxw
  have he₀_coe : ∀ i : ι,
      (e₀ i).1 = (1 : ℝ) ⊗ₜ[ℤ] u i - BR w ((1 : ℝ) ⊗ₜ[ℤ] u i) • xR := fun i ↦ by
    dsimp [e₀, πE]
    rw [coe_eichlerProj_apply]
    have hxr : BR xR ((1 : ℝ) ⊗ₜ[ℤ] u i) = 0 := by
      simp [BR, xR, baseChange_tmul, hxu i]
    rw [hxr, zero_smul, sub_zero]
  have hentry : ∀ (g : G) (i j : ι),
      -P (tMap g (e₀ j)) (e₀ i) = (B ((g.1 : M ≃ₗ[ℤ] M) (u j)) (u i) : ℝ) := fun g i j ↦ by
    have hP_val : -P (tMap g (e₀ j)) (e₀ i) = BR (tFun g (e₀ j)).1 (e₀ i).1 := by
      simp [P, tMap]
    have horth_i : BR (e₀ i).1 xR = 0 := by
      rw [hBR.eq]; exact (orth_pair_apply_zero (e₀ i)).1
    rw [hP_val]; dsimp [tFun]
    rw [((ht_prop g).1 (e₀ j)).2, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, hBR.eq xR (e₀ i).1, horth_i, smul_zero,
      sub_zero, he₀_coe j, map_sub, map_smul, hρ_xR g, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hBR.eq xR (e₀ i).1,
      horth_i, smul_zero, smul_zero, sub_zero]
    have hρu_x : BR (ρ g ((1 : ℝ) ⊗ₜ[ℤ] u j)) xR = 0 := by
      have h1 := hρ_isom g xR ((1 : ℝ) ⊗ₜ[ℤ] u j)
      have hxuR : BR xR ((1 : ℝ) ⊗ₜ[ℤ] u j) = 0 := by simp [BR, xR, baseChange_tmul, hxu j]
      rw [hρ_xR g, hxuR, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [hBR.eq]; exact (mul_eq_zero.mp h1).resolve_left (hε_ne g)
    rw [he₀_coe i, map_sub, map_smul, hρu_x, smul_zero, sub_zero]
    have hval : ρ g ((1 : ℝ) ⊗ₜ[ℤ] u j) = (1 : ℝ) ⊗ₜ[ℤ] ((g.1 : M ≃ₗ[ℤ] M) (u j)) := rfl
    rw [hval]; simp [BR, baseChange_tmul]
  let N : ℕ := Nat.ceil (∑ k : ι, P (e₀ k) (e₀ k))
  have hN_le : ∀ k : ι, P (e₀ k) (e₀ k) ≤ N := fun k ↦
    (Finset.single_le_sum (fun j _ ↦ hP_nn (e₀ j)) (Finset.mem_univ k)).trans (Nat.le_ceil _)
  have hentry_bdd : ∀ (g : G) (i j : ι),
      B ((g.1 : M ≃ₗ[ℤ] M) (u j)) (u i) ∈ Set.Icc (-(N : ℤ)) N := fun g i j ↦ by
    have hcs : P (tMap g (e₀ j)) (e₀ i) ^ 2 ≤ (N : ℝ) * (N : ℝ) := by
      refine (cauchy_schwarz_of_posDef hP_symm hP_pos (tMap g (e₀ j)) (e₀ i)).trans ?_
      rw [ht_isom]; exact mul_le_mul (hN_le j) (hN_le i) (hP_nn _) (Nat.cast_nonneg N)
    have hsq : ((B ((g.1 : M ≃ₗ[ℤ] M) (u j)) (u i) : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [← hentry g i j, neg_sq]; exact hcs.trans_eq (sq (N : ℝ)).symm
    have habs : |(B ((g.1 : M ≃ₗ[ℤ] M) (u j)) (u i) : ℝ)| ≤ N := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using sq_le_sq.mp hsq
    exact abs_le.mp (by exact_mod_cast habs)
  have : Finite ↥(Set.Icc (-(N : ℤ)) N) := (Set.finite_Icc _ _).to_subtype
  have : Finite Phi.range := by
    refine Finite.of_injective
      (fun q : Phi.range ↦
        (q.1.1, fun i j : ι ↦ (⟨_, hentry_bdd q.2.choose i j⟩ : Set.Icc (-(N : ℤ)) N)))
      fun q₁ q₂ hq ↦ ?_
    apply Subtype.ext; apply Prod.ext
    · exact congr_arg (fun z : ℤˣ × (ι → ι → Set.Icc (-(N : ℤ)) N) ↦ z.1) hq
    · apply Units.ext
      let D : Module.End ℝ E := (q₁.1.2 : Module.End ℝ E) - (q₂.1.2 : Module.End ℝ E)
      have hD_ij : ∀ i j : ι, P (D (e₀ j)) (e₀ i) = 0 := fun i j ↦ by
        have hij := congr_arg (fun z : ℤˣ × (ι → ι → Set.Icc (-(N : ℤ)) N) ↦ (z.2 i j : ℝ)) hq
        have hq1 : (q₁.1.2 : Module.End ℝ E) = tMap q₁.2.choose :=
          congr_arg Units.val (congr_arg Prod.snd q₁.2.choose_spec).symm
        have hq2 : (q₂.1.2 : Module.End ℝ E) = tMap q₂.2.choose :=
          congr_arg Units.val (congr_arg Prod.snd q₂.2.choose_spec).symm
        simp only [D, LinearMap.sub_apply, map_sub, hq1, hq2]
        linarith [hentry q₁.2.choose i j, hentry q₂.2.choose i j]
      have hD_j : ∀ j : ι, D (e₀ j) = 0 := fun j ↦ by
        have hperp : ∀ e : E, P (D (e₀ j)) e = 0 := fun e ↦ by
          have he : e ∈ Submodule.span ℝ (Set.range e₀) := hspan ▸ Submodule.mem_top
          induction he using Submodule.span_induction with
          | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hD_ij i j
          | zero => simp
          | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
          | smul _ _ _ ha => rw [map_smul, ha, smul_zero]
        by_contra hne; exact (hP_pos _ hne).ne' (hperp (D (e₀ j)))
      have hD0 : D = 0 := LinearMap.ext fun e ↦ by
        have he : e ∈ Submodule.span ℝ (Set.range e₀) := hspan ▸ Submodule.mem_top
        induction he using Submodule.span_induction with
        | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact hD_j j
        | zero => simp
        | add _ _ _ _ ha hb => simp [map_add, ha, hb]
        | smul _ _ _ ha => simp [map_smul, ha]
      exact sub_eq_zero.mp hD0
  let A : Subgroup G := Phi.ker
  refine ⟨A, Phi.normal_ker, inferInstance, fun a b ↦ ?_⟩
  have hA_x : ∀ c : A, ρ c.1 xR = xR := fun c ↦ by
    simpa [show ε c.1 = 1 from congr_arg Prod.fst (MonoidHom.mem_ker.mp c.2)] using hρ_xR c.1
  have hA_t : ∀ (c : A) (e : E), tFun c.1 e = e := fun c e ↦
    LinearMap.congr_fun (congr_arg Units.val (congr_arg Prod.snd (MonoidHom.mem_ker.mp c.2))) e
  let τ : A → E := fun c ↦ πE (ρ c.1 w)
  have hdw : ∀ d : A, ρ d.1 w = BR w (ρ d.1 w) • xR + w + (τ d).1 := fun d ↦ by
    have hxd : BR xR (ρ d.1 w) = 1 := by rw [← hA_x d, hρ_isom, hxw]
    have h1 := eq_add_eichlerProj hBR hxR_iso hww hxw (ρ d.1 w)
    change ρ d.1 w = BR w (ρ d.1 w) • xR + BR xR (ρ d.1 w) • w + (πE (ρ d.1 w)).1 at h1
    rw [hxd, one_smul] at h1; exact h1
  have hτ_mul : ∀ c d : A, τ (c * d) = τ c + τ d := fun c d ↦ by
    dsimp [τ]
    conv_lhs =>
      rw [map_mul, mul_apply_eq_comp, hdw d]
      simp only [πE, map_add, map_smul, hA_x c, eichlerProj_left hBR hxR_iso hww hxw, smul_zero,
        zero_add]
    exact congr_arg _ (hA_t c (τ d))
  have hτ_one : τ 1 = 0 := by
    dsimp [τ]; rw [map_one, one_apply_eq_self]
    exact eichlerProj_right hBR hxR_iso hww hxw
  have hτ_ker : ∀ c : A, τ c = 0 → c = 1 := fun c hc0 ↦ by
    have hcw : ρ c.1 w = BR w (ρ c.1 w) • xR + w := by simpa [hc0] using hdw c
    have hcw_eq : ρ c.1 w = w := by
      have h1 := hρ_isom c.1 w w; rw [hcw] at h1
      have hww' : BR w w = 0 := hww
      have hxw' : BR xR w = 1 := hxw
      have hwx' : BR w xR = 1 := by rw [hBR.eq w xR, hxw']
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hxR_iso, hww', hxw', hwx'] at h1
      rw [hcw, show BR w (ρ c.1 w) = 0 by linarith, zero_smul, zero_add]
    have hce_eq : ∀ e : E, ρ c.1 e.1 = e.1 := fun e ↦ by
      have h1 : (tFun c.1 e).1 = e.1 := congr_arg Subtype.val (hA_t c e)
      dsimp [tFun] at h1
      have hw0 : BR w (ρ c.1 e.1) = 0 := by rw [← hcw_eq, hρ_isom, (orth_pair_apply_zero e).2]
      rw [((ht_prop c.1).1 e).2, hw0, zero_smul, sub_zero] at h1; exact h1
    have hρ_id : ρ c.1 = 1 := LinearMap.ext fun y ↦ by
      conv_lhs => rw [eq_add_eichlerProj hBR hxR_iso hww hxw y]
      rw [map_add, map_add, map_smul, map_smul, hA_x c, hcw_eq, hce_eq (πE y),
        ← eq_add_eichlerProj hBR hxR_iso hww hxw y]; rfl
    have hcm : ∀ m : M, (c.1.1 : M ≃ₗ[ℤ] M) m = m := fun m ↦ tmul_one_int_injective hsep <| by
      have h1 : ((c.1.1 : M ≃ₗ[ℤ] M).toLinearMap.baseChange ℝ) ((1 : ℝ) ⊗ₜ[ℤ] m) =
          (1 : ℝ) ⊗ₜ[ℤ] m := LinearMap.congr_fun hρ_id ((1 : ℝ) ⊗ₜ[ℤ] m)
      rwa [LinearMap.baseChange_tmul] at h1
    exact Subtype.ext <| Subtype.ext <| Subtype.ext <| LinearEquiv.ext hcm
  have hcomm_τ : τ ((b * a)⁻¹ * (a * b)) = 0 := by
    have h1 := hτ_mul (b * a)⁻¹ (b * a); rw [inv_mul_cancel, hτ_one, hτ_mul] at h1
    rw [hτ_mul, hτ_mul a b, add_comm (τ a) (τ b)]; exact h1.symm
  exact (inv_mul_eq_one.mp (hτ_ker _ hcomm_τ)).symm

end IsotropicStabilizer

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- `-id` preserves `lorentzForm ℝ 1` yet fails `IsOrthochronousAt` at `(1, 0)`. -/
theorem not_isOrthochronousAt_neg_id_lorentzForm :
    (∀ x y, lorentzForm ℝ 1 (-x) (-y) = lorentzForm ℝ 1 x y) ∧
      ¬ (lorentzForm ℝ 1).IsOrthochronousAt (1, 0) (-LinearMap.id) :=
  ⟨fun _ _ ↦ by simp [lorentzForm_apply]; ring,
    fun h ↦ by have h2 := h.pos; simp [lorentzForm_apply] at h2; linarith⟩

/-- `lorentzRotationWitness.baseChange ℝ` is elliptic at `(1 : ℝ) ⊗ₜ[ℤ] (1, 0)`. -/
theorem isEllipticLorentz_baseChange_lorentzRotationWitness :
    ((lorentzForm ℤ 2).baseChange ℝ).IsEllipticLorentz ((1 : ℝ) ⊗ₜ[ℤ] (1, 0))
      (lorentzRotationWitness.baseChange ℝ) :=
  isEllipticLorentz_iff.mpr
    ⟨isOrthochronousAt_iff.mpr
      ⟨LinearMap.BilinForm.baseChange_baseChange_baseChange isIsometry_lorentzRotationWitness,
        by simp⟩, fun heq ↦ by
        have h1 := congr_arg (fun g ↦
          (lorentzFormBaseChangeEquiv ℤ ℝ 2 (g ((1 : ℝ) ⊗ₜ[ℤ] (0, ![1, 0])))).2 1) heq
        simp [lorentzRotationWitness_apply] at h1,
      (1 : ℝ) ⊗ₜ[ℤ] (1, 0), by simp,
      by rw [LinearMap.baseChange_tmul, lorentzRotationWitness_apply_timelike]⟩

/-- `lorentzHyperbolicWitness.baseChange ℝ` is loxodromic at `(1 : ℝ) ⊗ₜ[ℤ] (1, 0)`. -/
theorem isLoxodromicLorentz_baseChange_lorentzHyperbolicWitness :
    ((lorentzForm ℤ 2).baseChange ℝ).IsLoxodromicLorentz ((1 : ℝ) ⊗ₜ[ℤ] (1, 0))
      (lorentzHyperbolicWitness.baseChange ℝ) := by
  refine (isLoxodromicLorentz_iff_exists_charpoly_one_lt_norm
    (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ 2)
    (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp (isSymm_lorentzForm ℤ 2))))).mpr
    ⟨isOrthochronousAt_iff.mpr
      ⟨LinearMap.BilinForm.baseChange_baseChange_baseChange isIsometry_lorentzHyperbolicWitness,
        by simp [lorentzHyperbolicWitness_apply, lorentzForm_apply]⟩,
      ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ), ?_, aeval_charpoly_lorentzHyperbolicWitness.2⟩
  have hring : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [LinearMap.charpoly_baseChange, Polynomial.aeval_def, Polynomial.eval₂_map, hring]
  exact aeval_charpoly_lorentzHyperbolicWitness.1

/-- Integral parabolic Eichler transvection on `ℤ × (Fin 2 → ℤ)` fixing `(1, ![1, 0])`. -/
def lorentzParabolicWitness : (ℤ × (Fin 2 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 2 → ℤ)) where
  toFun u := (3 * u.1 - 2 * u.2 0 + 2 * u.2 1,
    ![2 * u.1 - u.2 0 + 2 * u.2 1, 2 * u.1 - 2 * u.2 0 + u.2 1])
  map_add' _ _ := by ext <;> [simp; (rename_i i; fin_cases i <;> simp)] <;> ring
  map_smul' _ _ := by ext <;> [simp; (rename_i i; fin_cases i <;> simp)] <;> ring

/-- Definitional unfolding of `lorentzParabolicWitness`. -/
theorem lorentzParabolicWitness_def (u : ℤ × (Fin 2 → ℤ)) :
    lorentzParabolicWitness u = (3 * u.1 - 2 * u.2 0 + 2 * u.2 1,
      ![2 * u.1 - u.2 0 + 2 * u.2 1, 2 * u.1 - 2 * u.2 0 + u.2 1]) := by rfl

@[simp, grind =] theorem lorentzParabolicWitness_apply (u : ℤ × (Fin 2 → ℤ)) :
    lorentzParabolicWitness u = (3 * u.1 - 2 * u.2 0 + 2 * u.2 1,
      ![2 * u.1 - u.2 0 + 2 * u.2 1, 2 * u.1 - 2 * u.2 0 + u.2 1]) := by rfl

/-- `lorentzParabolicWitness` preserves `lorentzForm ℤ 2`. -/
theorem isIsometry_lorentzParabolicWitness (u v : ℤ × (Fin 2 → ℤ)) :
    lorentzForm ℤ 2 (lorentzParabolicWitness u) (lorentzParabolicWitness v) =
      lorentzForm ℤ 2 u v := by
  simp only [lorentzForm_apply, lorentzParabolicWitness_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `lorentzParabolicWitness` is orthochronous at `(1, 0)`. -/
theorem orthochronous_lorentzParabolicWitness :
    0 < lorentzForm ℤ 2 (1, 0) (lorentzParabolicWitness (1, 0)) := by simp [lorentzForm_apply]

/-- `lorentzParabolicWitness` fixes the nonzero isotropic vector `(1, ![1, 0])`. -/
theorem lorentzParabolicWitness_apply_isotropic :
    lorentzParabolicWitness (1, ![1, 0]) = (1, ![1, 0]) := by
  ext <;> [norm_num; (rename_i i; fin_cases i <;> norm_num)]

/-- `lorentzParabolicWitness.baseChange ℝ` is parabolic at `(1 : ℝ) ⊗ₜ[ℤ] (1, 0)`. -/
theorem isParabolicLorentz_baseChange_lorentzParabolicWitness :
    ((lorentzForm ℤ 2).baseChange ℝ).IsParabolicLorentz ((1 : ℝ) ⊗ₜ[ℤ] (1, 0))
      (lorentzParabolicWitness.baseChange ℝ) := by
  let BR := (lorentzForm ℤ 2).baseChange ℝ
  let xR : ℝ ⊗[ℤ] (ℤ × (Fin 2 → ℤ)) := (1 : ℝ) ⊗ₜ[ℤ] (1, ![1, 0])
  let eR : ℝ ⊗[ℤ] (ℤ × (Fin 2 → ℤ)) := (1 : ℝ) ⊗ₜ[ℤ] (0, ![0, 1])
  have hxR_ne : xR ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun v ↦ BR ((1 : ℝ) ⊗ₜ[ℤ] (1, 0)) v) h0
    simp [BR, xR, lorentzForm_apply] at h1
  have hxR_iso : BR xR xR = 0 := by simp [BR, xR, lorentzForm_apply]
  have hshift : (BR eR).comp (lorentzParabolicWitness.baseChange ℝ) =
      BR eR - (2 : ℝ) • BR xR :=
    LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun r u ↦ by
      simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.baseChange_tmul, BR, eR, xR, baseChange_tmul, one_mul,
        Algebra.smul_def, eq_intCast, lorentzForm_apply, lorentzParabolicWitness_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
  have horth : BR.IsOrthochronousAt ((1 : ℝ) ⊗ₜ[ℤ] (1, 0))
      (lorentzParabolicWitness.baseChange ℝ) :=
    isOrthochronousAt_iff.mpr
      ⟨LinearMap.BilinForm.baseChange_baseChange_baseChange isIsometry_lorentzParabolicWitness,
        by simp [BR, lorentzParabolicWitness_apply, lorentzForm_apply]⟩
  refine isParabolicLorentz_iff.mpr ⟨horth, fun heq ↦ ?_, fun ⟨k, hk_pos, hfk⟩ ↦ ?_,
    xR, hxR_ne, hxR_iso, by rw [LinearMap.baseChange_tmul, lorentzParabolicWitness_apply_isotropic]⟩
  · have h1 := LinearMap.congr_fun hshift ((1 : ℝ) ⊗ₜ[ℤ] (1, 0))
    rw [LinearMap.comp_apply, heq] at h1; simp [BR, eR, xR, lorentzForm_apply] at h1
  · have h1 := LinearMap.congr_fun hshift k
    rw [LinearMap.comp_apply, hfk, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    have hBR := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp (isSymm_lorentzForm ℤ 2)))
    exact ((hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ 2).of_self_pos hBR hk_pos)
      |>.ne_zero_of_isotropic_ne_zero hxR_iso hxR_ne (by rw [hBR.eq]; linarith)

/-- No orthochronous isometry of `lorentzForm ℝ 1` is parabolic (`n ≥ 2` required). -/
theorem not_isParabolicLorentz_lorentzForm_one
    (f : (ℝ × (Fin 1 → ℝ)) →ₗ[ℝ] (ℝ × (Fin 1 → ℝ))) :
    ¬ (lorentzForm ℝ 1).IsParabolicLorentz (1, 0) f := by
  intro hpar
  rcases isParabolicLorentz_iff.mp hpar with ⟨hf, -, hno_timelike, x, hx_ne, hxx, hfx⟩
  have hxx' : x.1 ^ 2 = x.2 0 ^ 2 := by
    have h0 : x.1 * x.1 - x.2 0 * x.2 0 = 0 := by simpa [lorentzForm_apply] using hxx
    nlinarith
  have hx1 : x.1 ≠ 0 := fun h0 ↦ hx_ne <| by
    have hx20 : x.2 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [hxx', h0])
    ext <;> [exact h0; (rename_i i; fin_cases i; exact hx20)]
  have hx2 : x.2 0 ≠ 0 := fun h0 ↦ hx1 (sq_eq_zero_iff.mp (by nlinarith [hxx', h0]))
  let y : ℝ × (Fin 1 → ℝ) := (x.1, -x.2)
  have hyy : lorentzForm ℝ 1 y y = 0 := by simp [y, lorentzForm_apply]; nlinarith [hxx']
  have hxy : lorentzForm ℝ 1 x y = 2 * x.1 ^ 2 := by simp [y, lorentzForm_apply]; nlinarith [hxx']
  have hxfy : x.1 * (f y).1 - x.2 0 * (f y).2 0 = 2 * x.1 ^ 2 := by
    have h1 := hf.isIsometry x y; rw [hfx, hxy] at h1; simpa [lorentzForm_apply] using h1
  have hfyy : (f y).1 ^ 2 = (f y).2 0 ^ 2 := by
    have h1 := (hf.isIsometry y y).trans hyy; simp only [lorentzForm_apply, Fin.sum_univ_one] at h1
    nlinarith
  have hsq : (x.1 * (f y).1) ^ 2 = (x.2 0 * (f y).2 0) ^ 2 := by
    calc (x.1 * (f y).1) ^ 2 = x.1 ^ 2 * (f y).1 ^ 2 := by ring
      _ = x.2 0 ^ 2 * (f y).2 0 ^ 2 := by rw [hxx', hfyy]
      _ = (x.2 0 * (f y).2 0) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hx1 (sq_eq_zero_iff.mp (by linarith))
  · have hfy1 : (f y).1 = x.1 := mul_left_cancel₀ hx1 (by linarith)
    have hfy2 : (f y).2 0 = -x.2 0 := mul_left_cancel₀ hx2 (by nlinarith [hxx'])
    have hfy : f y = y := by ext <;> [exact hfy1; (rename_i i; fin_cases i; exact hfy2)]
    exact hno_timelike ⟨x + y, by simp [y, lorentzForm_apply]; nlinarith [sq_pos_of_ne_zero hx1],
      by simp [hfx, hfy]⟩

end Witnesses

end LinearMap.BilinForm
