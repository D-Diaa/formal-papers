module

public import PaperLib.Dynamics.Teichmuller.TraceField
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Holonomy-Field Normalization and Cylinder Deformation Calculus

Under standard Lean axioms, algebraic and dynamical infrastructure for translation surfaces, Veech
groups, and
cylinder deformations, building on `PaperLib.Dynamics.Teichmuller.TraceField`:

1. **McMullen's holonomy-field normalization**
   (`exists_gl2Pos_periods_mem_traceField_of_simple_hyperbolic`,
   `traceField_eq_closure_of_periods_mem_subfield`): given a rational period-action matrix
   $M \in M_d(\mathbb{Q})$ equivariant with a hyperbolic $A \in \mathrm{SL}(2, \mathbb{R})$ whose
   eigenvalues $\lambda, \lambda^{-1}$ ($|\lambda| > 1$) are simple eigenvalues of $M_{\mathbb{R}}$
   and non-degenerate periods $p : \mathrm{Fin}\,d \to \mathbb{C}$, there exists
   $h \in \mathrm{GL}_2^+(\mathbb{R})$ mapping all periods into $K + i K$, where
   $K = \mathbb{Q}(\mathrm{tr}\,A)$. Any subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$ preserving
   a $K$-defined non-degenerate period subgroup satisfies $k_\Gamma \le K$ (and hence
   $k_\Gamma = \mathbb{Q}(\mathrm{tr}\,A)$ when $A \in \Gamma$).
2. **Cylinder deformation and real-rel degeneration calculus**
   (`infinite_of_forall_pos_exists_lt`, `infinite_of_dense_orbit_open_persistence`,
   `exists_stretch_unitArea_and_small_area`, `exists_stretch_unitArea_and_small_subarea`,
   `exists_realRel_degeneration_time`, `finite_areas_of_finite_orbits`): elementary (Lean with
   standard axioms)
   analytic and dynamical tools underlying cylinder-area finiteness and Wright's cylinder-stretch
   and real-rel flows.
3. **Concrete `[Nontrivial]` witnesses**: McMullen normalization on $d = 2$ with
   $A = M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ ($\mathrm{tr}\,A = 3$,
   $\lambda = (3 + \sqrt{5})/2 \notin \mathbb{Q}$), explicit two-class stretch balancing, and
   explicit real-rel degeneration on two cylinders.

## Main declarations

- `Dynamics.exists_gl2Pos_diag_conj_of_isHyperbolicSL2`
- `Dynamics.exists_gl2Pos_periods_mem_traceField_of_simple_hyperbolic`
- `Dynamics.matrix_entries_mem_subfield_of_preserves_periods`
- `Dynamics.traceField_le_of_preserves_periods`
- `Dynamics.traceField_eq_closure_of_periods_mem_subfield`
- `Dynamics.infinite_of_forall_pos_exists_lt`
- `Dynamics.infinite_of_dense_orbit_open_persistence`
- `Dynamics.exists_stretch_unitArea_and_small_area`
- `Dynamics.exists_stretch_unitArea_and_small_subarea`
- `Dynamics.exists_realRel_degeneration_time`
- `Dynamics.finite_areas_of_finite_orbits`
- `Dynamics.finite_areas_of_finite_transversal`
- `Dynamics.mcmullen_witness_golden_periods`
- `Dynamics.stretch_balancing_witness_thirds`
- `Dynamics.realRel_degeneration_witness_two`
-/

@[expose] public section

open scoped Matrix MatrixGroups Topology

namespace Dynamics

/-! ### 1. McMullen's holonomy-field normalization theorem -/

/-- Any hyperbolic matrix $A \in \mathrm{SL}(2, \mathbb{R})$ with eigenvalue $\lambda$
($|\lambda| > 1$) is conjugate by a matrix $C \in \mathrm{GL}_2^+(\mathbb{R})$ to
$\mathrm{diag}(\lambda, \lambda^{-1})$. -/
theorem exists_gl2Pos_diag_conj_of_isHyperbolicSL2 {A : SL(2, ℝ)} {lam : ℝ}
    (hlam_abs : 1 < |lam|) (hlam_tr : lam + lam⁻¹ = Matrix.trace A.1) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, 0 < C.det ∧
      C * A.1 = Matrix.diagonal ![lam, lam⁻¹] * C := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlam_abs; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun heq ↦ by
    have h1 : |lam| * |lam| = 1 := by
      rw [← abs_mul]; nth_rw 2 [heq]; rw [mul_inv_cancel₀ hlam_ne, abs_one]
    nlinarith [abs_nonneg lam]
  have hchar : ∀ μ : ℝ, μ = lam ∨ μ = lam⁻¹ →
      (A.1ᵀ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := fun μ hμ ↦ by
    have hquad : μ ^ 2 - Matrix.trace A.1 * μ + 1 = 0 := by
      rcases hμ with rfl | rfl <;> (rw [← hlam_tr]; field_simp [hlam_ne]; ring)
    have hdet1 : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.prop
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    norm_num; linear_combination hquad + hdet1 + μ * (Matrix.trace_fin_two A.1)
  obtain ⟨r₁, hr₁0, hr₁_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hchar lam (Or.inl rfl))
  obtain ⟨r₂, hr₂0, hr₂_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hchar lam⁻¹ (Or.inr rfl))
  have hr₁ : A.1ᵀ.mulVec r₁ = lam • r₁ := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hr₁_eq
  have hr₂ : A.1ᵀ.mulVec r₂ = lam⁻¹ • r₂ := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hr₂_eq
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i with | 0 => r₁ j | 1 => r₂ j
  have hC₀_det_ne : C₀.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨u, hu0, hu⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [C₀.det_transpose]; exact hdet0)
    have hu_sum : u 0 • r₁ + u 1 • r₂ = 0 := by
      ext j
      simpa [C₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        mul_comm] using congr_fun hu j
    have hu_A : A.1ᵀ.mulVec (u 0 • r₁ + u 1 • r₂) = 0 := by rw [hu_sum, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hr₁, hr₂, smul_smul, smul_smul]
      at hu_A
    have hdiff : ((lam - lam⁻¹) * u 0) • r₁ = 0 := by
      have h1 : lam⁻¹ • (u 0 • r₁ + u 1 • r₂) = 0 := by rw [hu_sum, smul_zero]
      rw [smul_add, smul_smul, smul_smul] at h1
      have hsub := congr_arg₂ (· - ·) hu_A h1
      simp only [sub_zero] at hsub
      convert hsub using 1; ext j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
    have hu0_zero : u 0 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hr₁0)).resolve_left
        (sub_ne_zero.mpr hlam_ne_inv)
    have hu1_zero : u 1 = 0 := by
      rw [hu0_zero, zero_smul, zero_add] at hu_sum
      exact (smul_eq_zero.mp hu_sum).resolve_right hr₂0
    exact hu0 (by ext i; fin_cases i <;> simp [hu0_zero, hu1_zero])
  have hC₀_conj : C₀ * A.1 = Matrix.diagonal ![lam, lam⁻¹] * C₀ := by
    ext i j; fin_cases i
    · simpa [C₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.diagonal_apply, mul_comm] using congr_fun hr₁ j
    · simpa [C₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.diagonal_apply, mul_comm] using congr_fun hr₂ j
  rcases lt_or_gt_of_ne hC₀_det_ne with hneg | hpos
  · let flip : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    refine ⟨flip * C₀, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; linarith
    · rw [Matrix.mul_assoc, hC₀_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1; simp only [flip, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [mul_comm]
  · exact ⟨C₀, hpos, hC₀_conj⟩

private lemma exists_ne_zero_mulVec_subfield {d : ℕ} (L : Subfield ℝ)
    (M : Matrix (Fin d) (Fin d) ℚ) {μ : ℝ} (hμ : μ ∈ L)
    (hker : ∃ v : Fin d → ℝ, v ≠ 0 ∧ (M.map (Rat.castHom ℝ)).mulVec v = μ • v) :
    ∃ w : Fin d → L, w ≠ 0 ∧
      (M.map (Rat.castHom L)).mulVec w = (⟨μ, hμ⟩ : L) • w := by
  let M_L : Matrix (Fin d) (Fin d) L :=
    M.map (Rat.castHom L) - (⟨μ, hμ⟩ : L) • (1 : Matrix (Fin d) (Fin d) L)
  have hmap : M_L.map L.subtype = M.map (Rat.castHom ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M_L, Matrix.map_apply]
    · simp [M_L, Matrix.map_apply, hij]
  have hdet_real : (M.map (Rat.castHom ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).det = 0 := by
    obtain ⟨v, hv0, hv⟩ := hker
    exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v, hv0, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]⟩
  have hdet_L : M_L.det = 0 := by
    apply Subtype.ext
    have h : (M_L.det : ℝ) = (M_L.map L.subtype).det := by
      simpa [RingHom.mapMatrix_apply] using L.subtype.map_det M_L
    rw [h, hmap, hdet_real]; rfl
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_L
  exact ⟨w, hw0, by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw⟩

private lemma exists_smul_of_finrank_ker_eq_one {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hdim : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' T)) = 1)
    {v w : Fin d → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : T.mulVec v = 0) (hw : T.mulVec w = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • w := by
  obtain ⟨b, _, hb⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨cv, hcv⟩ := hb ⟨v, by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv⟩
  obtain ⟨cw, hcw⟩ := hb ⟨w, by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hw⟩
  have hcv_val : cv • (b : Fin d → ℝ) = v := congr_arg Subtype.val hcv
  have hcw_val : cw • (b : Fin d → ℝ) = w := congr_arg Subtype.val hcw
  have hcw0 : cw ≠ 0 := fun h0 ↦ hw0 (by rw [← hcw_val, h0, zero_smul])
  have hcv0 : cv ≠ 0 := fun h0 ↦ hv0 (by rw [← hcv_val, h0, zero_smul])
  exact ⟨cv / cw, div_ne_zero hcv0 hcw0, by
    rw [← hcw_val, smul_smul, div_mul_cancel₀ _ hcw0, hcv_val]⟩

private lemma mem_quad_ext_of_mem_closure {K : Subfield ℝ} {τ lam : ℝ}
    (hτ : τ ∈ K) (hlam_quad : lam ^ 2 = τ * lam - 1) (hlam_not : lam ∉ K)
    {x : ℝ} (hx : x ∈ Subfield.closure ({lam} : Set ℝ)) :
    ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ x = a + b * lam := by
  let E : Subfield ℝ :=
    { carrier := {y : ℝ | ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ y = a + b * lam}
      zero_mem' := ⟨0, 0, K.zero_mem, K.zero_mem, by ring⟩
      one_mem' := ⟨1, 0, K.one_mem, K.zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, K.add_mem ha₁ ha₂, K.add_mem hb₁ hb₂, by ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨-a, -b, K.neg_mem ha, K.neg_mem hb, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * τ,
          K.sub_mem (K.mul_mem ha₁ ha₂) (K.mul_mem hb₁ hb₂),
          K.add_mem (K.add_mem (K.mul_mem ha₁ hb₂) (K.mul_mem hb₁ ha₂))
            (K.mul_mem (K.mul_mem hb₁ hb₂) hτ), ?_⟩
        linear_combination (b₁ * b₂) * hlam_quad
      inv_mem' := by
        rintro y ⟨a, b, ha, hb, rfl⟩
        by_cases h0 : a + b * lam = 0
        · rw [h0, inv_zero]; exact ⟨0, 0, K.zero_mem, K.zero_mem, by ring⟩
        · set norm_val : ℝ := a ^ 2 + a * b * τ + b ^ 2
          have hnorm_mem : norm_val ∈ K :=
            K.add_mem (K.add_mem (K.pow_mem ha 2) (K.mul_mem (K.mul_mem ha hb) hτ)) (K.pow_mem hb 2)
          have hprod : (a + b * lam) * (a + b * τ - b * lam) = norm_val := by
            linear_combination -(b ^ 2) * hlam_quad
          have hnorm_ne : norm_val ≠ 0 := fun hzn ↦ by
            have h2 : a + b * τ - b * lam = 0 := (mul_eq_zero.mp (hprod.trans hzn)).resolve_left h0
            by_cases hb0 : b = 0
            · exact h0 (by subst hb0; linarith)
            · exact hlam_not (by
                rw [show lam = (a + b * τ) / b from eq_div_of_mul_eq hb0 (by linarith)]
                exact K.div_mem (K.add_mem ha (K.mul_mem hb hτ)) hb)
          refine ⟨(a + b * τ) / norm_val, -b / norm_val,
            K.div_mem (K.add_mem ha (K.mul_mem hb hτ)) hnorm_mem,
            K.div_mem (K.neg_mem hb) hnorm_mem, (eq_inv_of_mul_eq_one_right ?_).symm⟩
          rw [show (a + b * lam) * ((a + b * τ) / norm_val + -b / norm_val * lam) =
            ((a + b * lam) * (a + b * τ - b * lam)) / norm_val by ring, hprod, div_self hnorm_ne] }
  have hle : Subfield.closure ({lam} : Set ℝ) ≤ E :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨0, 1, K.zero_mem, K.one_mem, by ring⟩)
  exact hle hx

private lemma exists_eigenvector_mul_subfield {d : ℕ} (L : Subfield ℝ)
    (M : Matrix (Fin d) (Fin d) ℚ) {μ : ℝ} (hμ : μ ∈ L)
    (hsimple : Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (M.map (Rat.castHom ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1)
    {v : Fin d → ℝ} (hv0 : v ≠ 0) (hv : (M.map (Rat.castHom ℝ)).mulVec v = μ • v) :
    ∃ (w : Fin d → L) (c : ℝ), w ≠ 0 ∧ c ≠ 0 ∧
      (M.map (Rat.castHom ℝ)).mulVec (fun j ↦ (w j : ℝ)) = μ • (fun j ↦ (w j : ℝ)) ∧
      v = c • (fun j ↦ (w j : ℝ)) := by
  obtain ⟨w, hw0, hw_eig⟩ := exists_ne_zero_mulVec_subfield L M hμ ⟨v, hv0, hv⟩
  let wR : Fin d → ℝ := fun j ↦ (w j : ℝ)
  have hwR0 : wR ≠ 0 := fun h0 ↦ hw0 (funext fun j ↦ Subtype.ext (congr_fun h0 j))
  have hwR_eig : (M.map (Rat.castHom ℝ)).mulVec wR = μ • wR := by
    ext j
    have hj := congr_arg L.subtype (congr_fun hw_eig j)
    simpa [Matrix.mulVec, dotProduct, wR, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using hj
  have hker : ∀ u : Fin d → ℝ, (M.map (Rat.castHom ℝ)).mulVec u = μ • u →
      (M.map (Rat.castHom ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec u = 0 := fun u hu ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_self]
  obtain ⟨c, hc0, hv_eq⟩ :=
    exists_smul_of_finrank_ker_eq_one hsimple hv0 hwR0 (hker v hv) (hker wR hwR_eig)
  exact ⟨w, c, hw0, hc0, hwR_eig, hv_eq⟩

private lemma mcmullen_quad_case {d : ℕ} {K : Subfield ℝ} {τ lam : ℝ}
    (M : Matrix (Fin d) (Fin d) ℚ) (hτ_K : τ ∈ K)
    (hlam_tr : lam + lam⁻¹ = τ) (hlam_ne : lam ≠ 0) (hlam_ne_inv : lam ≠ lam⁻¹)
    (hlam_quad : lam ^ 2 = τ * lam - 1) (hlam_K : lam ∉ K)
    (hsimple_neg : Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (M.map (Rat.castHom ℝ) - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1)
    {q : Fin d → ℂ} {wPos : Fin d → Subfield.closure ({lam} : Set ℝ)} {cPos : ℝ}
    (hcPos_ne : cPos ≠ 0) (hwPos_ne : wPos ≠ 0)
    (hwPosR_eig : (M.map (Rat.castHom ℝ)).mulVec (fun j ↦ (wPos j : ℝ)) =
      lam • (fun j ↦ (wPos j : ℝ)))
    (hq_re_eq : (fun j ↦ (q j).re) = cPos • (fun j ↦ (wPos j : ℝ)))
    (hvNeg_ne : (fun j ↦ (q j).im) ≠ 0)
    (hvNeg_eig : (M.map (Rat.castHom ℝ)).mulVec (fun j ↦ (q j).im) = lam⁻¹ • (fun j ↦ (q j).im)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, 0 < B.det ∧
      ∀ j, (matTwoRealAct B (q j)).re ∈ K ∧ (matTwoRealAct B (q j)).im ∈ K := by
  have hcoeff : ∀ j : Fin d, ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ (wPos j : ℝ) = a + b * lam := fun j ↦
    mem_quad_ext_of_mem_closure hτ_K hlam_quad hlam_K (wPos j).2
  choose a b ha_K hb_K hwPos_ab using hcoeff
  have hlin_indep : ∀ u v : ℝ, u ∈ K → v ∈ K → u + v * lam = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv huv
    by_cases hv0 : v = 0
    · exact ⟨by simpa [hv0] using huv, hv0⟩
    · exfalso; apply hlam_K
      have hlam_eq : lam = -u / v := by apply eq_div_of_mul_eq hv0; linarith
      rw [hlam_eq]; exact K.div_mem (K.neg_mem hu) hv
  let wNegR : Fin d → ℝ := fun j ↦ a j + b j * lam⁻¹
  have hwNegR_ne : wNegR ≠ 0 := by
    intro h0; apply hwPos_ne; ext j
    have hj : a j + b j * lam⁻¹ = 0 := congr_fun h0 j
    have hj' : (a j + b j * τ) + (-b j) * lam = 0 := by
      have hinv : lam⁻¹ = τ - lam := by linarith
      rw [hinv] at hj; linarith
    obtain ⟨h1, h2⟩ := hlin_indep (a j + b j * τ) (-b j)
      (K.add_mem (ha_K j) (K.mul_mem (hb_K j) hτ_K)) (K.neg_mem (hb_K j)) hj'
    have hbj : b j = 0 := by linarith
    have haj : a j = 0 := by rw [hbj, zero_mul, add_zero] at h1; exact h1
    change (wPos j : ℝ) = 0; rw [hwPos_ab j, haj, hbj]; ring
  have hinv_quad : lam⁻¹ ^ 2 = τ * lam⁻¹ - 1 := by
    have h1 : lam⁻¹ * (lam + lam⁻¹) = lam⁻¹ * τ := congr_arg (lam⁻¹ * ·) hlam_tr
    rw [mul_add, inv_mul_cancel₀ hlam_ne] at h1; linarith [sq lam⁻¹]
  have hwNegR_eig : (M.map (Rat.castHom ℝ)).mulVec wNegR = lam⁻¹ • wNegR := by
    ext j
    have hpos_j := congr_fun hwPosR_eig j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom,
      Pi.smul_apply, smul_eq_mul, hwPos_ab] at hpos_j
    have hsplit : ∀ r : ℝ, ∑ k : Fin d, (M j k : ℝ) * (a k + b k * r) =
        (∑ k : Fin d, (M j k : ℝ) * a k) + (∑ k : Fin d, (M j k : ℝ) * b k) * r := fun r ↦ by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit lam, show lam * (a j + b j * lam) = (-b j) + (a j + b j * τ) * lam by
      linear_combination b j * hlam_quad] at hpos_j
    have hMa_K : (∑ k : Fin d, (M j k : ℝ) * a k) ∈ K :=
      K.sum_mem fun k _ ↦ K.mul_mem (SubfieldClass.ratCast_mem K (M j k)) (ha_K k)
    have hMb_K : (∑ k : Fin d, (M j k : ℝ) * b k) ∈ K :=
      K.sum_mem fun k _ ↦ K.mul_mem (SubfieldClass.ratCast_mem K (M j k)) (hb_K k)
    obtain ⟨heq_a, heq_b⟩ := hlin_indep _ _
      (K.sub_mem hMa_K (K.neg_mem (hb_K j)))
      (K.sub_mem hMb_K (K.add_mem (ha_K j) (K.mul_mem (hb_K j) hτ_K))) (by linarith)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom,
      Pi.smul_apply, smul_eq_mul, wNegR]
    rw [hsplit lam⁻¹, show ∑ k : Fin d, (M j k : ℝ) * a k = -b j by linarith,
      show ∑ k : Fin d, (M j k : ℝ) * b k = a j + b j * τ by linarith]
    linear_combination -b j * hinv_quad
  obtain ⟨cNeg, hcNeg_ne, hvNeg_eq⟩ := exists_smul_of_finrank_ker_eq_one hsimple_neg hvNeg_ne
    hwNegR_ne
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvNeg_eig, sub_self])
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hwNegR_eig, sub_self])
  set δ : ℝ := lam - lam⁻¹
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hlam_ne_inv
  have htwo_K : (2 : ℝ) ∈ K := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact K.add_mem K.one_mem K.one_mem
  have haligned : ∃ (a' b' : Fin d → ℝ) (c₁ c₂ : ℝ),
      (∀ j, a' j ∈ K) ∧ (∀ j, b' j ∈ K) ∧ 0 < c₁ * c₂ ∧
      (∀ j, (q j).re = c₁ * (a' j + b' j * lam)) ∧
      (∀ j, (q j).im = c₂ * (a' j + b' j * lam⁻¹)) := by
    by_cases hpos : 0 < cPos * cNeg
    · refine ⟨a, b, cPos, cNeg, ha_K, hb_K, hpos,
        fun j ↦ by simpa [Pi.smul_apply, smul_eq_mul, hwPos_ab j] using congr_fun hq_re_eq j,
        fun j ↦ by simpa [Pi.smul_apply, smul_eq_mul, wNegR] using congr_fun hvNeg_eq j⟩
    · have hneg : cPos * cNeg < 0 := lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hcPos_ne hcNeg_ne)
      refine ⟨fun j ↦ -a j * τ - 2 * b j, fun j ↦ 2 * a j + b j * τ, cPos / δ, -cNeg / δ,
        fun j ↦ K.sub_mem (K.mul_mem (K.neg_mem (ha_K j)) hτ_K) (K.mul_mem htwo_K (hb_K j)),
        fun j ↦ K.add_mem (K.mul_mem htwo_K (ha_K j)) (K.mul_mem (hb_K j) hτ_K), ?_, ?_, ?_⟩
      · rw [show (cPos / δ) * (-cNeg / δ) = -(cPos * cNeg) / δ ^ 2 by field_simp [hδ_ne]]
        exact div_pos (neg_pos.mpr hneg) (sq_pos_of_ne_zero hδ_ne)
      · intro j
        have hj : (q j).re = cPos * (a j + b j * lam) := by
          simpa [Pi.smul_apply, smul_eq_mul, hwPos_ab j] using congr_fun hq_re_eq j
        have hid : δ * (a j + b j * lam) = -a j * τ - 2 * b j + (2 * a j + b j * τ) * lam := by
          rw [show δ = 2 * lam - τ by linarith]; linear_combination 2 * b j * hlam_quad
        rw [hj]; dsimp only; rw [← hid]; field_simp [hδ_ne]
      · intro j
        have hj : (q j).im = cNeg * (a j + b j * lam⁻¹) := by
          simpa [Pi.smul_apply, smul_eq_mul, wNegR] using congr_fun hvNeg_eq j
        have hid : (-δ) * (a j + b j * lam⁻¹) =
            -a j * τ - 2 * b j + (2 * a j + b j * τ) * lam⁻¹ := by
          rw [show -δ = 2 * lam⁻¹ - τ by linarith]; linear_combination 2 * b j * hinv_quad
        rw [hj]; dsimp only; rw [← hid]; field_simp [hδ_ne]
  obtain ⟨a', b', c₁, c₂, ha'_K, hb'_K, hc₁c₂_pos, hq_re, hq_im⟩ := haligned
  have hc₁_ne : c₁ ≠ 0 := left_ne_zero_of_mul hc₁c₂_pos.ne'
  have hc₂_ne : c₂ ≠ 0 := right_ne_zero_of_mul hc₁c₂_pos.ne'
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c₁⁻¹, c₂⁻¹]
  have hB₁_det : 0 < B₁.det := by
    rw [Matrix.det_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_inv]; exact inv_pos.mpr hc₁c₂_pos
  set sgn : ℝ := if 0 < δ then 1 else -1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -sgn * δ⁻¹ | 1, 1 => sgn * δ⁻¹
  have hS_det : 0 < S.det := by
    rw [Matrix.det_fin_two]; simp only [S, Matrix.of_apply, one_mul]
    rw [show sgn * δ⁻¹ - -sgn * δ⁻¹ = 2 * (sgn * δ⁻¹) by ring]
    by_cases hδ_pos : 0 < δ
    · simp only [sgn, hδ_pos, ↓reduceIte, one_mul]; exact mul_pos two_pos (inv_pos.mpr hδ_pos)
    · have hδ_neg : δ < 0 := lt_of_le_of_ne (not_lt.mp hδ_pos) hδ_ne
      simp only [sgn, hδ_pos, ↓reduceIte, neg_mul, one_mul]
      exact mul_pos two_pos (neg_pos.mpr (inv_neg''.mpr hδ_neg))
  refine ⟨S * B₁, by rw [Matrix.det_mul]; exact mul_pos hS_det hB₁_det, fun j ↦ ?_⟩
  rw [matTwoRealAct_mul]
  have hB₁_re : (matTwoRealAct B₁ (q j)).re = a' j + b' j * lam := by
    simp only [matTwoRealAct_re, B₁, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, add_zero]
    rw [hq_re j, inv_mul_cancel_left₀ hc₁_ne]
  have hB₁_im : (matTwoRealAct B₁ (q j)).im = a' j + b' j * lam⁻¹ := by
    simp only [matTwoRealAct_im, B₁, Matrix.diagonal_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_add]
    rw [hq_im j, inv_mul_cancel_left₀ hc₂_ne]
  constructor
  · rw [matTwoRealAct_re, hB₁_re, hB₁_im]; simp only [S, Matrix.of_apply, one_mul]
    rw [show a' j + b' j * lam + (a' j + b' j * lam⁻¹) = 2 * a' j + b' j * τ by
      linear_combination b' j * hlam_tr]
    exact K.add_mem (K.mul_mem htwo_K (ha'_K j)) (K.mul_mem (hb'_K j) hτ_K)
  · rw [matTwoRealAct_im, hB₁_re, hB₁_im]; simp only [S, Matrix.of_apply]
    rw [show -sgn * δ⁻¹ * (a' j + b' j * lam) + sgn * δ⁻¹ * (a' j + b' j * lam⁻¹) =
      -sgn * b' j * (δ⁻¹ * δ) by simp only [δ]; ring, inv_mul_cancel₀ hδ_ne, mul_one]
    have hsgn_K : -sgn ∈ K := by
      by_cases hδ_pos : 0 < δ <;> simp [sgn, hδ_pos, K.one_mem, K.neg_mem]
    exact K.mul_mem hsgn_K (hb'_K j)

/-- **McMullen's Holonomy-Field Normalization Theorem**: let $M \in M_d(\mathbb{Q})$ be a rational
matrix equivariant with a hyperbolic matrix $A \in \mathrm{SL}(2, \mathbb{R})$ on a non-degenerate
period tuple $p : \mathrm{Fin}\,d \to \mathbb{C}$, and suppose its eigenvalues $\lambda,
\lambda^{-1}$ ($|\lambda| > 1$) are simple eigenvalues of $M_{\mathbb{R}}$. Then there exists an
orientation-preserving matrix $h \in \mathrm{GL}_2^+(\mathbb{R})$ mapping every period $p_j$ into
$K + i K$, where $K = \mathbb{Q}(\mathrm{tr}\,A)$. -/
theorem exists_gl2Pos_periods_mem_traceField_of_simple_hyperbolic {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℚ) (A : SL(2, ℝ))
    (p : Fin d → ℂ)
    (hequiv : ∀ j, matTwoRealAct A.1 (p j) = ∑ k, (M j k : ℝ) • p k)
    (hnondeg : ∃ j₁ j₂ : Fin d, (p j₁).re * (p j₂).im - (p j₁).im * (p j₂).re ≠ 0)
    (lam : ℝ) (hlam_abs : 1 < |lam|) (hlam_tr : lam + lam⁻¹ = Matrix.trace A.1)
    (hsimple_pos : Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (M.map (Rat.castHom ℝ) - lam • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1)
    (hsimple_neg : Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (M.map (Rat.castHom ℝ) - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℝ, 0 < h.det ∧
      ∀ j, (matTwoRealAct h (p j)).re ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ) ∧
        (matTwoRealAct h (p j)).im ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ) := by
  set τ : ℝ := Matrix.trace A.1
  set K : Subfield ℝ := Subfield.closure ({τ} : Set ℝ)
  set L : Subfield ℝ := Subfield.closure ({lam} : Set ℝ)
  have hτ_K : τ ∈ K := Subfield.subset_closure (Set.mem_singleton τ)
  have hlam_L : lam ∈ L := Subfield.subset_closure (Set.mem_singleton lam)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlam_abs; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun heq ↦ by
    have h1 : |lam| * |lam| = 1 := by
      rw [← abs_mul]; nth_rw 2 [heq]; rw [mul_inv_cancel₀ hlam_ne, abs_one]
    nlinarith [abs_nonneg lam]
  have hlam_quad : lam ^ 2 = τ * lam - 1 := by
    have h1 : lam * (lam + lam⁻¹) = lam * τ := congr_arg (lam * ·) hlam_tr
    rw [mul_add, mul_inv_cancel₀ hlam_ne] at h1; linarith
  obtain ⟨C, hC_det, hC_conj⟩ := exists_gl2Pos_diag_conj_of_isHyperbolicSL2 hlam_abs hlam_tr
  let q : Fin d → ℂ := fun j ↦ matTwoRealAct C (p j)
  let vPos : Fin d → ℝ := fun j ↦ (q j).re
  let vNeg : Fin d → ℝ := fun j ↦ (q j).im
  have hq_equiv : ∀ j, matTwoRealAct (Matrix.diagonal ![lam, lam⁻¹]) (q j) =
      ∑ k, (M j k : ℝ) • q k := fun j ↦ by
    calc matTwoRealAct (Matrix.diagonal ![lam, lam⁻¹]) (matTwoRealAct C (p j))
        = matTwoRealAct (Matrix.diagonal ![lam, lam⁻¹] * C) (p j) := (matTwoRealAct_mul _ _ _).symm
      _ = matTwoRealAct (C * A.1) (p j) := by rw [hC_conj]
      _ = matTwoRealAct C (matTwoRealAct A.1 (p j)) := matTwoRealAct_mul _ _ _
      _ = matTwoRealAct C (∑ k, (M j k : ℝ) • p k) := by rw [hequiv j]
      _ = ∑ k, (M j k : ℝ) • matTwoRealAct C (p k) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hvPos_eig : (M.map (Rat.castHom ℝ)).mulVec vPos = lam • vPos := by
    ext j; have hre := congr_arg Complex.re (hq_equiv j)
    simp only [matTwoRealAct_re, Matrix.diagonal_apply, Matrix.cons_val_zero, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, add_zero, Complex.re_sum, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre
    simpa [Matrix.mulVec, dotProduct, vPos, Pi.smul_apply, smul_eq_mul] using hre.symm
  have hvNeg_eig : (M.map (Rat.castHom ℝ)).mulVec vNeg = lam⁻¹ • vNeg := by
    ext j; have him := congr_arg Complex.im (hq_equiv j)
    simp only [matTwoRealAct_im, Matrix.diagonal_apply, Matrix.cons_val_one, Fin.isValue,
      one_ne_zero, ↓reduceIte, zero_mul, zero_add, Complex.im_sum, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at him
    simpa [Matrix.mulVec, dotProduct, vNeg, Pi.smul_apply, smul_eq_mul] using him.symm
  have hq_nondeg : ∃ j₁ j₂ : Fin d, vPos j₁ * vNeg j₂ - vNeg j₁ * vPos j₂ ≠ 0 := by
    obtain ⟨j₁, j₂, hj⟩ := hnondeg
    refine ⟨j₁, j₂, ?_⟩
    rw [show vPos j₁ * vNeg j₂ - vNeg j₁ * vPos j₂ =
      C.det * ((p j₁).re * (p j₂).im - (p j₁).im * (p j₂).re) by
      simp only [vPos, vNeg, q, matTwoRealAct_re, matTwoRealAct_im, Matrix.det_fin_two]; ring]
    exact mul_ne_zero hC_det.ne' hj
  have hvPos_ne : vPos ≠ 0 := fun h0 ↦ by
    obtain ⟨j₁, j₂, hj⟩ := hq_nondeg; rw [h0] at hj; simp at hj
  have hvNeg_ne : vNeg ≠ 0 := fun h0 ↦ by
    obtain ⟨j₁, j₂, hj⟩ := hq_nondeg; rw [h0] at hj; simp at hj
  obtain ⟨wPos, cPos, hwPos_ne, hcPos_ne, hwPosR_eig, hvPos_eq⟩ :=
    exists_eigenvector_mul_subfield L M hlam_L hsimple_pos hvPos_ne hvPos_eig
  by_cases hlam_K : lam ∈ K
  · have hLK : L ≤ K := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hlam_K)
    obtain ⟨wNeg, cNeg, _, hcNeg_ne, _, hvNeg_eq⟩ :=
      exists_eigenvector_mul_subfield K M (K.inv_mem hlam_K) hsimple_neg hvNeg_ne hvNeg_eig
    set ε : ℝ := if 0 < cPos * cNeg then 1 else -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![cPos⁻¹, ε * cNeg⁻¹]
    have hB_det : 0 < B.det := by
      rw [Matrix.det_diagonal]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hpos : 0 < cPos * cNeg
      · simp only [ε, hpos, ↓reduceIte, one_mul]; rw [← mul_inv]; exact inv_pos.mpr hpos
      · have hneg : cPos * cNeg < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hcPos_ne hcNeg_ne)
        simp only [ε, hpos, ↓reduceIte, neg_mul, one_mul, mul_neg, ← mul_inv]
        exact neg_pos.mpr (inv_neg''.mpr hneg)
    refine ⟨B * C, by rw [Matrix.det_mul]; exact mul_pos hB_det hC_det, fun j ↦ ?_⟩
    rw [matTwoRealAct_mul]
    have hvPj : (q j).re = cPos * (wPos j : ℝ) := by
      simpa [vPos, Pi.smul_apply, smul_eq_mul] using congr_fun hvPos_eq j
    have hvNj : (q j).im = cNeg * (wNeg j : ℝ) := by
      simpa [vNeg, Pi.smul_apply, smul_eq_mul] using congr_fun hvNeg_eq j
    constructor
    · have hre : (matTwoRealAct B (matTwoRealAct C (p j))).re = cPos⁻¹ * (q j).re := by
        change (matTwoRealAct B (q j)).re = cPos⁻¹ * (q j).re
        simp only [matTwoRealAct_re, B, Matrix.diagonal_apply, Matrix.cons_val_zero,
          Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, add_zero]
      rw [hre, hvPj, inv_mul_cancel_left₀ hcPos_ne]; exact hLK (wPos j).2
    · have him : (matTwoRealAct B (matTwoRealAct C (p j))).im = ε * cNeg⁻¹ * (q j).im := by
        change (matTwoRealAct B (q j)).im = ε * cNeg⁻¹ * (q j).im
        simp only [matTwoRealAct_im, B, Matrix.diagonal_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_add]
      rw [him, hvNj, mul_assoc, inv_mul_cancel_left₀ hcNeg_ne]
      have hε_K : ε ∈ K := by
        by_cases hpos : 0 < cPos * cNeg <;> simp [ε, hpos, K.one_mem, K.neg_mem]
      exact K.mul_mem hε_K (wNeg j).2
  · obtain ⟨B, hB_det, hB_mem⟩ := mcmullen_quad_case M hτ_K hlam_tr hlam_ne hlam_ne_inv
      hlam_quad hlam_K hsimple_neg hcPos_ne hwPos_ne hwPosR_eig hvPos_eq hvNeg_ne hvNeg_eig
    refine ⟨B * C, by rw [Matrix.det_mul]; exact mul_pos hB_det hC_det, fun j ↦ ?_⟩
    rw [matTwoRealAct_mul]; exact hB_mem j

/-- If a matrix $B \in M_2(\mathbb{R})$ maps two linearly independent vectors $z_1, z_2 \in K + i K$
into $K + i K$, then all four entries of $B$ belong to $K$. -/
theorem matrix_entries_mem_subfield_of_preserves_periods {K : Subfield ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {z₁ z₂ : ℂ}
    (hz₁ : z₁.re ∈ K ∧ z₁.im ∈ K) (hz₂ : z₂.re ∈ K ∧ z₂.im ∈ K)
    (hnondeg : z₁.re * z₂.im - z₁.im * z₂.re ≠ 0)
    (hBz₁ : (matTwoRealAct B z₁).re ∈ K ∧ (matTwoRealAct B z₁).im ∈ K)
    (hBz₂ : (matTwoRealAct B z₂).re ∈ K ∧ (matTwoRealAct B z₂).im ∈ K) :
    ∀ i j : Fin 2, B i j ∈ K := by
  set D : ℝ := z₁.re * z₂.im - z₁.im * z₂.re
  have hD_K : D ∈ K := K.sub_mem (K.mul_mem hz₁.1 hz₂.2) (K.mul_mem hz₁.2 hz₂.1)
  have h00 : B 0 0 = ((matTwoRealAct B z₁).re * z₂.im - (matTwoRealAct B z₂).re * z₁.im) / D := by
    apply eq_div_of_mul_eq hnondeg
    simp only [matTwoRealAct_re, D]; ring
  have h01 : B 0 1 = (z₁.re * (matTwoRealAct B z₂).re - z₂.re * (matTwoRealAct B z₁).re) / D := by
    apply eq_div_of_mul_eq hnondeg
    simp only [matTwoRealAct_re, D]; ring
  have h10 : B 1 0 = ((matTwoRealAct B z₁).im * z₂.im - (matTwoRealAct B z₂).im * z₁.im) / D := by
    apply eq_div_of_mul_eq hnondeg
    simp only [matTwoRealAct_im, D]; ring
  have h11 : B 1 1 = (z₁.re * (matTwoRealAct B z₂).im - z₂.re * (matTwoRealAct B z₁).im) / D := by
    apply eq_div_of_mul_eq hnondeg
    simp only [matTwoRealAct_im, D]; ring
  intro i j
  fin_cases i <;> fin_cases j
  · change B 0 0 ∈ K
    rw [h00]; exact K.div_mem (K.sub_mem (K.mul_mem hBz₁.1 hz₂.2) (K.mul_mem hBz₂.1 hz₁.2)) hD_K
  · change B 0 1 ∈ K
    rw [h01]; exact K.div_mem (K.sub_mem (K.mul_mem hz₁.1 hBz₂.1) (K.mul_mem hz₂.1 hBz₁.1)) hD_K
  · change B 1 0 ∈ K
    rw [h10]; exact K.div_mem (K.sub_mem (K.mul_mem hBz₁.2 hz₂.2) (K.mul_mem hBz₂.2 hz₁.2)) hD_K
  · change B 1 1 ∈ K
    rw [h11]; exact K.div_mem (K.sub_mem (K.mul_mem hz₁.1 hBz₂.2) (K.mul_mem hz₂.1 hBz₁.2)) hD_K

/-- If a subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$ preserves the additive subgroup generated
by a non-degenerate family of periods $p : \mathrm{Fin}\,d \to K + i K$, then every $B \in \Gamma$
has entries in $K$, and hence `traceField Γ ≤ K`. -/
theorem traceField_le_of_preserves_periods {d : ℕ} (K : Subfield ℝ) (p : Fin d → ℂ)
    (hp : ∀ j, (p j).re ∈ K ∧ (p j).im ∈ K)
    (hnondeg : ∃ j₁ j₂ : Fin d, (p j₁).re * (p j₂).im - (p j₁).im * (p j₂).re ≠ 0)
    (Γ : Subgroup SL(2, ℝ))
    (hpres : ∀ B ∈ Γ, ∀ j, matTwoRealAct B.1 (p j) ∈ AddSubgroup.closure (Set.range p)) :
    (∀ B ∈ Γ, ∀ i j : Fin 2, B.1 i j ∈ K) ∧ traceField Γ ≤ K := by
  let SubK : AddSubgroup ℂ :=
    { carrier := {z : ℂ | z.re ∈ K ∧ z.im ∈ K}
      zero_mem' := ⟨K.zero_mem, K.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨K.add_mem hx.1 hy.1, K.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨K.neg_mem hx.1, K.neg_mem hx.2⟩ }
  have hclos : AddSubgroup.closure (Set.range p) ≤ SubK :=
    (AddSubgroup.closure_le SubK).mpr (by rintro _ ⟨j, rfl⟩; exact hp j)
  obtain ⟨j₁, j₂, hj⟩ := hnondeg
  have hentries : ∀ B ∈ Γ, ∀ i j : Fin 2, B.1 i j ∈ K := fun B hB ↦
    matrix_entries_mem_subfield_of_preserves_periods (hp j₁) (hp j₂) hj
      (hclos (hpres B hB j₁)) (hclos (hpres B hB j₂))
  refine ⟨hentries, Subfield.closure_le.mpr ?_⟩
  rintro _ ⟨⟨B, hB⟩, rfl⟩; dsimp only
  rw [Matrix.trace_fin_two]
  exact K.add_mem (hentries B hB 0 0) (hentries B hB 1 1)

/-- **Trace-field equality for subfield-valued periods**: if $\Gamma \le \mathrm{SL}(2, \mathbb{R})$
contains $A$ and preserves the additive subgroup generated by a non-degenerate family of periods
in $\mathbb{Q}(\mathrm{tr}\,A) + i \mathbb{Q}(\mathrm{tr}\,A)$, then
`traceField Γ = Subfield.closure {Matrix.trace A.1}`. -/
theorem traceField_eq_closure_of_periods_mem_subfield {d : ℕ} {A : SL(2, ℝ)}
    {Γ : Subgroup SL(2, ℝ)} (hA : A ∈ Γ) (p : Fin d → ℂ)
    (hp : ∀ j, (p j).re ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ) ∧
      (p j).im ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ))
    (hnondeg : ∃ j₁ j₂ : Fin d, (p j₁).re * (p j₂).im - (p j₁).im * (p j₂).re ≠ 0)
    (hpres : ∀ B ∈ Γ, ∀ j, matTwoRealAct B.1 (p j) ∈ AddSubgroup.closure (Set.range p)) :
    traceField Γ = Subfield.closure ({Matrix.trace A.1} : Set ℝ) := by
  refine le_antisymm
    (traceField_le_of_preserves_periods _ p hp hnondeg Γ hpres).2
    (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (trace_mem_traceField hA)))

/-! ### 2. Cylinder deformation and real-rel degeneration calculus -/

/-- Any set of real numbers containing arbitrarily small positive elements is infinite. -/
theorem infinite_of_forall_pos_exists_lt {S : Set ℝ}
    (hsmall : ∀ ε > 0, ∃ a ∈ S, 0 < a ∧ a < ε) : S.Infinite := by
  intro hfin
  obtain ⟨a₀, ha₀S, ha₀_pos, _⟩ := hsmall 1 one_pos
  have hSpos_fin : (S ∩ Set.Ioi (0 : ℝ)).Finite := hfin.subset Set.inter_subset_left
  have hSpos_ne : (S ∩ Set.Ioi (0 : ℝ)).Nonempty := ⟨a₀, ha₀S, ha₀_pos⟩
  let F : Finset ℝ := hSpos_fin.toFinset
  have hF_ne : F.Nonempty := (Set.Finite.toFinset_nonempty hSpos_fin).mpr hSpos_ne
  set m : ℝ := F.min' hF_ne
  have hm_mem : m ∈ S ∩ Set.Ioi (0 : ℝ) :=
    hSpos_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)
  obtain ⟨a, haS, ha_pos, ha_lt⟩ := hsmall m hm_mem.2
  have ha_F : a ∈ F := hSpos_fin.mem_toFinset.mpr ⟨haS, ha_pos⟩
  exact absurd ha_lt (not_lt.mpr (Finset.min'_le F a ha_F))

/-- **Orbit-density and open-persistence infinitude criterion**: if `areas : X → Set ℝ` is
`SL(2, ℝ)`-invariant and has open persistence (any cylinder area $a \in \mathrm{areas}(y)$ persists
within $\delta$ on a neighborhood of $y$), and the orbit closure
$\overline{\mathrm{SL}(2, \mathbb{R}) \cdot x}$ contains points with arbitrarily small positive
areas, then `areas x` is infinite. -/
theorem infinite_of_dense_orbit_open_persistence {X : Type*} [TopologicalSpace X]
    [MulAction SL(2, ℝ) X] (areas : X → Set ℝ)
    (hinv : ∀ (g : SL(2, ℝ)) (y : X), areas (g • y) = areas y)
    (hpersist : ∀ (y : X), ∀ a ∈ areas y, ∀ δ > 0,
      ∀ᶠ z in 𝓝 y, ∃ a' ∈ areas z, 0 < a' ∧ |a' - a| < δ)
    {x : X}
    (hsmall : ∀ ε > 0, ∃ y ∈ closure (MulAction.orbit SL(2, ℝ) x),
      ∃ a ∈ areas y, 0 < a ∧ a ≤ ε) :
    (areas x).Infinite := by
  apply infinite_of_forall_pos_exists_lt
  intro ε hε
  obtain ⟨y, hy_clos, a, ha_y, ha_pos, ha_le⟩ := hsmall (ε / 2) (half_pos hε)
  have hopen := hpersist y a ha_y (ε / 2) (half_pos hε)
  have hmem_nhds : {z : X | ∃ a' ∈ areas z, 0 < a' ∧ |a' - a| < ε / 2} ∈ 𝓝 y := hopen
  obtain ⟨z, ⟨a', ha'_z, ha'_pos, ha'_dist⟩, hz_orb⟩ :=
    mem_closure_iff_nhds.mp hy_clos _ hmem_nhds
  obtain ⟨g, rfl⟩ := hz_orb
  rw [hinv g x] at ha'_z
  refine ⟨a', ha'_z, ha'_pos, ?_⟩
  have hlt : a' - a < ε / 2 := (abs_lt.mp ha'_dist).2
  linarith

/-- **Two-class cylinder vertical stretch area balancing**: given two positive total cylinder-class
areas $a_C, a_D > 0$ and remaining area $a_{\mathrm{rest}}$ with
$a_C + a_D + a_{\mathrm{rest}} = 1$, for every $\varepsilon > 0$ there exist $t, s > 0$ such that
$e^{-t} a_C + e^s a_D + a_{\mathrm{rest}} = 1$ and $0 < e^{-t} a_C < \varepsilon$. -/
theorem exists_stretch_unitArea_and_small_area {aC aD aRest ε : ℝ}
    (haC : 0 < aC) (haD : 0 < aD)
    (hsum : aC + aD + aRest = 1) (hε : 0 < ε) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * aC + Real.exp s * aD + aRest = 1 ∧
      0 < Real.exp (-t) * aC ∧ Real.exp (-t) * aC < ε := by
  set δ : ℝ := min (aC / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos haC) (half_pos hε)
  have hδ_lt_aC : δ < aC := lt_of_le_of_lt (min_le_left _ _) (half_lt_self haC)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  set t : ℝ := Real.log (aC / δ)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hδ_pos).mpr hδ_lt_aC)
  have hexp_t : Real.exp (-t) * aC = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos haC hδ_pos), inv_div]
    exact div_mul_cancel₀ δ haC.ne'
  set ratio : ℝ := 1 + (aC - δ) / aD
  have hratio_gt : 1 < ratio := by
    have : 0 < (aC - δ) / aD := div_pos (sub_pos.mpr hδ_lt_aC) haD
    linarith
  set s : ℝ := Real.log ratio
  have hs_pos : 0 < s := Real.log_pos hratio_gt
  have hexp_s : Real.exp s * aD = aD + (aC - δ) := by
    rw [Real.exp_log (lt_trans zero_lt_one hratio_gt)]
    simp only [ratio]; field_simp [haD.ne']
  refine ⟨t, s, ht_pos, hs_pos, ?_, ?_, ?_⟩
  · rw [hexp_t, hexp_s]; linarith
  · rw [hexp_t]; exact hδ_pos
  · rw [hexp_t]; exact hδ_lt_ε

/-- Per-cylinder specialization of `Dynamics.exists_stretch_unitArea_and_small_area`: if an
individual cylinder in class $C$ has area $c_{\mathrm{area}} \in (0, a_C]$, the same stretch
parameters $(t, s)$ preserve unit total area and shrink $e^{-t} c_{\mathrm{area}}$ below
$\varepsilon$. -/
theorem exists_stretch_unitArea_and_small_subarea {aC aD aRest cArea ε : ℝ}
    (haC : 0 < aC) (haD : 0 < aD)
    (hsum : aC + aD + aRest = 1) (hcArea_pos : 0 < cArea) (hcArea_le : cArea ≤ aC)
    (hε : 0 < ε) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * aC + Real.exp s * aD + aRest = 1 ∧
      0 < Real.exp (-t) * cArea ∧ Real.exp (-t) * cArea < ε := by
  obtain ⟨t, s, ht, hs, hunit, _, hsmall⟩ :=
    exists_stretch_unitArea_and_small_area haC haD hsum hε
  refine ⟨t, s, ht, hs, hunit, mul_pos (Real.exp_pos _) hcArea_pos, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcArea_le (Real.exp_pos _).le) hsmall

/-- **Real-rel linear height degeneration**: given $n$ cylinders of circumferences $c_j > 0$,
heights $h_j > 0$ ($\sum c_j h_j = 1$), and a nonzero area-preserving height-velocity vector
$v : \mathrm{Fin}\,n \to \mathbb{R}$ ($\sum c_j v_j = 0$, $\exists j, v_j \ne 0$), there exists
a first collision time $t^* > 0$ such that:
1. all heights $h_j + t v_j$ remain strictly positive for $t \in [0, t^*)$;
2. total area $\sum c_j (h_j + t v_j) = 1$ for all $t \in \mathbb{R}$;
3. some cylinder $j_0$ degenerates at $t^*$ ($h_{j_0} + t^* v_{j_0} = 0$ with $v_{j_0} < 0$); and
4. for every $\varepsilon > 0$, there exists $t \in (0, t^*)$ with all heights positive and
   $c_{j_0} (h_{j_0} + t v_{j_0}) < \varepsilon$. -/
theorem exists_realRel_degeneration_time {n : ℕ} (c h v : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (hh : ∀ j, 0 < h j)
    (harea : ∑ j, c j * h j = 1) (hvel_sum : ∑ j, c j * v j = 0)
    (hvel_ne : ∃ j, v j ≠ 0) :
    ∃ tStar : ℝ, 0 < tStar ∧
      (∀ t ∈ Set.Ico 0 tStar, ∀ j, 0 < h j + t * v j) ∧
      (∀ t : ℝ, ∑ j, c j * (h j + t * v j) = 1) ∧
      (∃ j₀ : Fin n, h j₀ + tStar * v j₀ = 0 ∧ v j₀ < 0 ∧
        ∀ ε > 0, ∃ t ∈ Set.Ioo 0 tStar,
          (∀ j, 0 < h j + t * v j) ∧ c j₀ * (h j₀ + t * v j₀) < ε) := by
  classical
  have hex_neg : ∃ j : Fin n, v j < 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨j₁, hj₁⟩ := hvel_ne
    have hj₁_pos : 0 < c j₁ * v j₁ :=
      mul_pos (hc j₁) (lt_of_le_of_ne (hno j₁) (Ne.symm hj₁))
    have hsum_pos : 0 < ∑ j, c j * v j :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hc j).le (hno j)) ⟨j₁, Finset.mem_univ j₁, hj₁_pos⟩
    linarith
  let negIdx : Finset (Fin n) := Finset.univ.filter fun j ↦ v j < 0
  have hneg_ne : negIdx.Nonempty := by
    obtain ⟨j, hj⟩ := hex_neg
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let ratios : Finset ℝ := negIdx.image fun j ↦ -h j / v j
  have hratios_ne : ratios.Nonempty := hneg_ne.image _
  set tStar : ℝ := ratios.min' hratios_ne with htStar_def
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hratios_ne)
  have htStar_eq : tStar = -h j₀ / v j₀ := htStar_def.trans hj₀_eq.symm
  have hv₀_neg : v j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
  have htStar_pos : 0 < tStar := by
    rw [htStar_eq]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hh j₀)) hv₀_neg
  have hpos_on : ∀ t ∈ Set.Ico 0 tStar, ∀ j, 0 < h j + t * v j := by
    intro t ⟨ht0, ht_lt⟩ j
    by_cases hvj : v j < 0
    · have hj_mem : j ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
      have hle : tStar ≤ -h j / v j :=
        Finset.min'_le ratios (-h j / v j) (Finset.mem_image_of_mem _ hj_mem)
      have ht_lt_ratio : t < -h j / v j := lt_of_lt_of_le ht_lt hle
      have hmul : -h j < t * v j := by
        have := mul_lt_mul_of_neg_right ht_lt_ratio hvj
        rwa [div_mul_cancel₀ _ hvj.ne] at this
      linarith
    · have hvj_nonneg : 0 ≤ v j := not_lt.mp hvj
      linarith [hh j, mul_nonneg ht0 hvj_nonneg]
  have harea_t : ∀ t : ℝ, ∑ j, c j * (h j + t * v j) = 1 := fun t ↦ by
    have hsplit : ∑ j, c j * (h j + t * v j) =
        (∑ j, c j * h j) + t * (∑ j, c j * v j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, harea, hvel_sum, mul_zero, add_zero]
  have hj₀_zero : h j₀ + tStar * v j₀ = 0 := by
    rw [htStar_eq, div_mul_cancel₀ _ hv₀_neg.ne]; ring
  refine ⟨tStar, htStar_pos, hpos_on, harea_t, j₀, hj₀_zero, hv₀_neg, ?_⟩
  intro ε hε
  set δ : ℝ := min (tStar / 2) (ε / (2 * c j₀ * (-v j₀)))
  have hdenom_pos : 0 < 2 * c j₀ * (-v j₀) :=
    mul_pos (mul_pos two_pos (hc j₀)) (neg_pos.mpr hv₀_neg)
  have hδ_pos : 0 < δ := lt_min (half_pos htStar_pos) (div_pos hε hdenom_pos)
  have hδ_lt_tStar : δ < tStar := lt_of_le_of_lt (min_le_left _ _) (half_lt_self htStar_pos)
  set t : ℝ := tStar - δ
  have ht_pos : 0 < t := sub_pos.mpr hδ_lt_tStar
  have ht_lt : t < tStar := sub_lt_self tStar hδ_pos
  refine ⟨t, ⟨ht_pos, ht_lt⟩, hpos_on t ⟨ht_pos.le, ht_lt⟩, ?_⟩
  have hval : c j₀ * (h j₀ + t * v j₀) = δ * (c j₀ * (-v j₀)) := by
    have h1 : h j₀ + t * v j₀ = (h j₀ + tStar * v j₀) + δ * (-v j₀) := by simp only [t]; ring
    rw [h1, hj₀_zero, zero_add]; ring
  rw [hval]
  have hδ_le : δ ≤ ε / (2 * c j₀ * (-v j₀)) := min_le_right _ _
  have hprod_le : δ * (c j₀ * (-v j₀)) ≤ ε / 2 := by
    calc δ * (c j₀ * (-v j₀))
        ≤ (ε / (2 * c j₀ * (-v j₀))) * (c j₀ * (-v j₀)) :=
          mul_le_mul_of_nonneg_right hδ_le (mul_pos (hc j₀) (neg_pos.mpr hv₀_neg)).le
      _ = ε / 2 := by field_simp [(hc j₀).ne', hv₀_neg.ne]
  linarith

/-- **Finite-orbit cusp finiteness**: if a group $\Gamma$ acts on a type of directions $D$ with
finitely many orbits, each direction $d \in D$ contributes a finite set of cylinder areas
`dirAreas d : Set ℝ`, and `dirAreas` is $\Gamma$-invariant, then the union $\bigcup_{d \in D}
\mathrm{dirAreas}(d)$ is finite. -/
theorem finite_areas_of_finite_orbits {Γ D : Type*} [Group Γ] [MulAction Γ D]
    (hfin_orb : Finite (MulAction.orbitRel.Quotient Γ D))
    (dirAreas : D → Set ℝ)
    (hfin_dir : ∀ d : D, (dirAreas d).Finite)
    (hinv : ∀ (g : Γ) (d : D), dirAreas (g • d) = dirAreas d) :
    (⋃ d : D, dirAreas d).Finite := by
  let _ : Finite (MulAction.orbitRel.Quotient Γ D) := hfin_orb
  let rep : MulAction.orbitRel.Quotient Γ D → D := Quotient.out
  have hsub : (⋃ d : D, dirAreas d) ⊆ ⋃ q : MulAction.orbitRel.Quotient Γ D, dirAreas (rep q) := by
    intro a ha
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨Quotient.mk (MulAction.orbitRel Γ D) d, ?_⟩
    have hrel : MulAction.orbitRel Γ D (rep (Quotient.mk (MulAction.orbitRel Γ D) d)) d :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Γ D) d))
    obtain ⟨g, hg⟩ := hrel
    rw [← hg, hinv g d]
    exact hd
  exact (Set.finite_iUnion fun q ↦ hfin_dir (rep q)).subset hsub

/-- Finite-transversal formulation of `Dynamics.finite_areas_of_finite_orbits`: if every direction
in $S \subseteq D$ lies in the $\Gamma$-orbit of some representative in a finite transversal $F$,
and `dirAreas` is $\Gamma$-invariant and pointwise finite, then $\bigcup_{d \in S}
\mathrm{dirAreas}(d)$ is finite. -/
theorem finite_areas_of_finite_transversal {Γ D : Type*} [Group Γ] [MulAction Γ D]
    {S : Set D} {F : Finset D}
    (htrans : ∀ d ∈ S, ∃ g : Γ, ∃ d₀ ∈ F, g • d₀ = d)
    (dirAreas : D → Set ℝ)
    (hfin_dir : ∀ d₀ ∈ F, (dirAreas d₀).Finite)
    (hinv : ∀ (g : Γ) (d : D), dirAreas (g • d) = dirAreas d) :
    (⋃ d ∈ S, dirAreas d).Finite := by
  have hsub : (⋃ d ∈ S, dirAreas d) ⊆ ⋃ d₀ ∈ F, dirAreas d₀ := by
    intro a ha
    obtain ⟨d, hdS, ha_d⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨g, d₀, hd₀F, rfl⟩ := htrans d hdS
    rw [hinv g d₀] at ha_d
    exact Set.mem_iUnion₂.mpr ⟨d₀, hd₀F, ha_d⟩
  exact (F.finite_toSet.biUnion hfin_dir).subset hsub

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

/-- Positive `[Nontrivial]` witness for Case 2 ($\lambda \notin K$) of McMullen's holonomy-field
normalization theorem: for $A = M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{Z})$, we have $\mathrm{tr}\,A = 3$, $K = \mathbb{Q}(3) = \mathbb{Q}$,
and $\lambda = (3 + \sqrt{5})/2 \notin K$; every period vector equivariant under $(A, M)$ with
non-degenerate real and imaginary parts is mapped by some $h \in \mathrm{GL}_2^+(\mathbb{R})$
into $\mathbb{Q} + i \mathbb{Q}$. -/
theorem mcmullen_witness_golden_periods :
    let A : SL(2, ℝ) :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1,
        by rw [Matrix.det_fin_two]; norm_num⟩
    let lam : ℝ := (3 + Real.sqrt 5) / 2
    let p : Fin 2 → ℂ := ![⟨1, 0⟩, ⟨0, 1⟩]
    lam ∉ Subfield.closure ({Matrix.trace A.1} : Set ℝ) ∧
      ∃ h : Matrix (Fin 2) (Fin 2) ℝ, 0 < h.det ∧
        ∀ j, (matTwoRealAct h (p j)).re ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ) ∧
          (matTwoRealAct h (p j)).im ∈ Subfield.closure ({Matrix.trace A.1} : Set ℝ) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1
  let A : SL(2, ℝ) :=
    ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1,
      by rw [Matrix.det_fin_two]; norm_num⟩
  let lam : ℝ := (3 + Real.sqrt 5) / 2
  let p : Fin 2 → ℂ := ![⟨1, 0⟩, ⟨0, 1⟩]
  have htr : Matrix.trace A.1 = 3 := by rw [Matrix.trace_fin_two]; norm_num [A]
  have hK_le_rat : Subfield.closure ({Matrix.trace A.1} : Set ℝ) ≤ (Rat.castHom ℝ).fieldRange := by
    rw [htr]; exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨3, by norm_num⟩)
  have hlam_not_K : lam ∉ Subfield.closure ({Matrix.trace A.1} : Set ℝ) := fun hmem ↦ by
    obtain ⟨q, hq⟩ := hK_le_rat hmem
    have hq_val : (q : ℝ) = lam := by simpa using hq
    exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))
      ⟨2 * q - 3, by push_cast; dsimp only [lam] at hq_val; linarith⟩
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, show (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 by rw [hsq5]; norm_num]
  have hlam_gt : 1 < lam := by dsimp only [lam]; linarith
  have hlam_abs : 1 < |lam| := by rwa [abs_of_pos (by linarith)]
  have hlam_ne : lam ≠ 0 := by linarith
  have hlam_tr : lam + lam⁻¹ = Matrix.trace A.1 := by
    rw [htr]; apply mul_left_cancel₀ hlam_ne
    rw [mul_add, mul_inv_cancel₀ hlam_ne]; dsimp only [lam]; nlinarith [hsq5]
  have hM_map : M.map (Rat.castHom ℝ) = A.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, A]
  have hequiv : ∀ j, matTwoRealAct A.1 (p j) = ∑ k, (M j k : ℝ) • p k := fun j ↦ by
    fin_cases j <;> apply Complex.ext <;>
      simp [A, M, p, matTwoRealAct_re, matTwoRealAct_im, Fin.sum_univ_two]
  have hker_dim : ∀ μ : ℝ, μ ^ 2 - 3 * μ + 1 = 0 →
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        (M.map (Rat.castHom ℝ) - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 1 := fun μ hμ ↦ by
    rw [hM_map, finrank_eq_one_iff']
    let b0 : Fin 2 → ℝ := ![1, μ - 2]
    have hb0_ker : b0 ∈ LinearMap.ker (Matrix.toLin'
        (A.1 - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]; ext i; fin_cases i
      · simp [A, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [A, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    refine ⟨⟨b0, hb0_ker⟩, fun h0 ↦ by simpa [b0] using congr_fun (congr_arg Subtype.val h0) 0, ?_⟩
    rintro ⟨w, hw⟩; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw
    have hw0 : (2 - μ) * w 0 + w 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hw 0
    refine ⟨w 0, Subtype.ext ?_⟩; ext i; fin_cases i
    · simp [b0]
    · change w 0 * b0 1 = w 1; rw [show b0 1 = μ - 2 from rfl]; linarith
  have hlam_quad : lam ^ 2 - 3 * lam + 1 = 0 := by dsimp only [lam]; nlinarith [hsq5]
  have hinv_quad : lam⁻¹ ^ 2 - 3 * lam⁻¹ + 1 = 0 :=
    (mul_eq_zero.mp ((show lam ^ 2 * (lam⁻¹ ^ 2 - 3 * lam⁻¹ + 1) = lam ^ 2 - 3 * lam + 1 by
      field_simp [hlam_ne]; ring).trans hlam_quad)).resolve_left (pow_ne_zero 2 hlam_ne)
  exact ⟨hlam_not_K, exists_gl2Pos_periods_mem_traceField_of_simple_hyperbolic
    M A p hequiv ⟨0, 1, by simp [p]⟩ lam hlam_abs hlam_tr
    (hker_dim lam hlam_quad) (hker_dim lam⁻¹ hinv_quad)⟩

/-- Concrete `[Nontrivial]` witness for `Dynamics.exists_stretch_unitArea_and_small_area` with
$a_C = a_D = a_{\mathrm{rest}} = 1/3$ and $\varepsilon = 1/10$. -/
theorem stretch_balancing_witness_thirds :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * (1 / 3) + Real.exp s * (1 / 3) + (1 / 3) = 1 ∧
      0 < Real.exp (-t) * (1 / 3) ∧ Real.exp (-t) * (1 / 3) < 1 / 10 :=
  exists_stretch_unitArea_and_small_area (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `[Nontrivial]` witness for `Dynamics.exists_realRel_degeneration_time` on two
cylinders with circumferences `![1, 1]`, heights `![1/2, 1/2]`, and velocities `![1, -1]`,
degenerating at $t^* = 1/2$. -/
theorem realRel_degeneration_witness_two :
    ∃ tStar : ℝ, tStar = 1 / 2 ∧ 0 < tStar ∧
      (∀ t ∈ Set.Ico 0 tStar, ∀ j : Fin 2, 0 < (![(1 / 2 : ℝ), 1 / 2] j) + t * (![1, -1] j)) ∧
      (∀ t : ℝ, ∑ j : Fin 2, (![(1 : ℝ), 1] j) * ((![1 / 2, 1 / 2] j) + t * (![1, -1] j)) = 1) ∧
      (![(1 / 2 : ℝ), 1 / 2] (1 : Fin 2) + tStar * (![1, -1] (1 : Fin 2)) = 0) :=
  ⟨1 / 2, rfl, by norm_num, fun t ⟨ht0, ht_lt⟩ j ↦ by fin_cases j <;> simp <;> linarith,
    fun t ↦ by simp [Fin.sum_univ_two]; ring, by norm_num⟩

end Dynamics
