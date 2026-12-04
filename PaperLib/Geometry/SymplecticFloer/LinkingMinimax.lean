module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Topology.FixedPoint.AcuteAngleZero
import TauCeti.Analysis.ODE.GlobalSolution

/-! Finite-dimensional Rabinowitz linking minimax theorem via negative gradient flow. -/

public section

open Filter Metric Set Topology

namespace TauCeti

section LinkingGeometry

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The linking cylinder $\Sigma = \{ (y, s e) \in Y \oplus Z \mid \|y\| \le \tau,\;. -/
def linkingSigma (e : Z) (τ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | ‖WithLp.fst u‖ ≤ τ ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ ∧ WithLp.snd u = s • e}

/-- The boundary $\partial \Sigma$ of the linking cylinder $\Sigma$. -/
def linkingSigmaBoundary (e : Z) (τ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | u ∈ linkingSigma e τ ∧ (‖WithLp.fst u‖ = τ ∨ WithLp.snd u = 0 ∨ WithLp.snd u = τ • e)}

/-- The linking sphere $\Gamma = \{ (0, z) \in Y \oplus Z \mid \|z\| = \rho \}$. -/
def linkingGamma (ρ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | WithLp.fst u = 0 ∧ ‖WithLp.snd u‖ = ρ}

@[simp]
theorem mem_linkingSigma_iff {e : Z} {τ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingSigma e τ ↔
      ‖WithLp.fst u‖ ≤ τ ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ ∧ WithLp.snd u = s • e :=
  Iff.rfl

@[simp]
theorem mem_linkingSigmaBoundary_iff {e : Z} {τ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingSigmaBoundary e τ ↔
      u ∈ linkingSigma e τ ∧ (‖WithLp.fst u‖ = τ ∨ WithLp.snd u = 0 ∨ WithLp.snd u = τ • e) :=
  Iff.rfl

omit [NormedSpace ℝ Z] in
@[simp]
theorem mem_linkingGamma_iff {ρ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingGamma (Y := Y) (Z := Z) ρ ↔ WithLp.fst u = 0 ∧ ‖WithLp.snd u‖ = ρ :=
  Iff.rfl

theorem linkingSigma_nonempty (e : Z) {τ : ℝ} (hτ : 0 ≤ τ) :
    (linkingSigma (Y := Y) e τ).Nonempty := by
  refine ⟨0, ?_, 0, le_rfl, hτ, by simp⟩
  simpa using hτ

theorem isCompact_linkingSigma [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (e : Z) {τ : ℝ} :
    IsCompact (linkingSigma (Y := Y) e τ) := by
  let Φ : (Y × ℝ) → WithLp 2 (Y × Z) := fun p ↦ WithLp.toLp 2 (p.1, p.2 • e)
  have hΦ : Continuous Φ :=
    (WithLp.prod_continuous_toLp 2 Y Z).comp
      (continuous_fst.prodMk (continuous_snd.smul continuous_const))
  have hcomp : IsCompact (closedBall (0 : Y) τ ×ˢ Icc (0 : ℝ) τ) :=
    (isCompact_closedBall (0 : Y) τ).prod isCompact_Icc
  have heq : Φ '' (closedBall (0 : Y) τ ×ˢ Icc (0 : ℝ) τ) = linkingSigma e τ := by
    ext u
    simp only [mem_image, mem_prod, mem_closedBall, dist_zero_right, mem_Icc,
      mem_linkingSigma_iff, Φ]
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs0, hsτ⟩, rfl⟩
      exact ⟨hy, s, hs0, hsτ, rfl⟩
    · rintro ⟨hu1, s, hs0, hsτ, hu2⟩
      refine ⟨(WithLp.fst u, s), ⟨hu1, hs0, hsτ⟩, ?_⟩
      exact WithLp.ofLp_injective 2 (Prod.ext rfl hu2.symm)
  rw [← heq]
  exact hcomp.image hΦ

theorem exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {e : Z} (he : ‖e‖ = 1)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ)
    {h : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)} (hh : Continuous h)
    (hbdry : ∀ u ∈ linkingSigmaBoundary e τ, h u = u) :
    ∃ u ∈ linkingSigma e τ, h u ∈ linkingGamma ρ := by
  let K : Set (WithLp 2 (Y × ℝ)) := {w | ‖WithLp.fst w‖ ≤ τ ∧ 0 ≤ WithLp.snd w ∧ WithLp.snd w ≤ τ}
  let p₀ : WithLp 2 (Y × ℝ) := WithLp.toLp 2 (0, ρ)
  let embed : WithLp 2 (Y × ℝ) → WithLp 2 (Y × Z) :=
    fun w ↦ WithLp.toLp 2 (WithLp.fst w, WithLp.snd w • e)
  let G : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) :=
    fun w ↦ WithLp.toLp 2 (WithLp.fst (h (embed w)), ‖WithLp.snd (h (embed w))‖ - ρ)
  have hof1 : Continuous (fun w : WithLp 2 (Y × ℝ) ↦ WithLp.fst w) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 Y ℝ)
  have hof2 : Continuous (fun w : WithLp 2 (Y × ℝ) ↦ WithLp.snd w) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 Y ℝ)
  have hembed_cont : Continuous embed :=
    (WithLp.prod_continuous_toLp 2 Y Z).comp (hof1.prodMk (hof2.smul continuous_const))
  have hG_cont : Continuous G := by
    have h1 : Continuous fun w : WithLp 2 (Y × ℝ) ↦ WithLp.fst (h (embed w)) :=
      continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 Y Z).comp (hh.comp hembed_cont))
    have h2 : Continuous fun w : WithLp 2 (Y × ℝ) ↦ ‖WithLp.snd (h (embed w))‖ - ρ :=
      (continuous_norm.comp
        (continuous_snd.comp
          ((WithLp.prod_continuous_ofLp 2 Y Z).comp (hh.comp hembed_cont)))).sub continuous_const
    exact (WithLp.prod_continuous_toLp 2 Y ℝ).comp (h1.prodMk h2)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {w : WithLp 2 (Y × ℝ) | ‖WithLp.fst w‖ ≤ τ} :=
      isClosed_le (continuous_norm.comp hof1) continuous_const
    have h2 : IsClosed {w : WithLp 2 (Y × ℝ) | 0 ≤ WithLp.snd w} :=
      isClosed_le continuous_const hof2
    have h3 : IsClosed {w : WithLp 2 (Y × ℝ) | WithLp.snd w ≤ τ} :=
      isClosed_le hof2 continuous_const
    exact h1.inter (h2.inter h3)
  have hK_open_sub :
      {w : WithLp 2 (Y × ℝ) | ‖WithLp.fst w‖ < τ ∧ 0 < WithLp.snd w ∧ WithLp.snd w < τ} ⊆
        interior K := by
    refine interior_maximal (fun w ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) ?_
    exact (isOpen_lt (continuous_norm.comp hof1) continuous_const).inter
      ((isOpen_lt continuous_const hof2).inter (isOpen_lt hof2 continuous_const))
  have hG_frontier : ∀ w ∈ K, w ∉ interior K → G w = w - p₀ := by
    intro w hw hnotint
    have hbd_case : ‖WithLp.fst w‖ = τ ∨ WithLp.snd w = 0 ∨ WithLp.snd w = τ := by
      by_contra hnot
      push Not at hnot
      exact hnotint (hK_open_sub ⟨lt_of_le_of_ne hw.1 hnot.1,
        lt_of_le_of_ne hw.2.1 (Ne.symm hnot.2.1), lt_of_le_of_ne hw.2.2 hnot.2.2⟩)
    have hmem_bd : embed w ∈ linkingSigmaBoundary e τ := by
      refine ⟨⟨hw.1, WithLp.snd w, hw.2.1, hw.2.2, rfl⟩, ?_⟩
      rcases hbd_case with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by change WithLp.snd w • e = 0; rw [h2, zero_smul]))
      · exact Or.inr (Or.inr (by change WithLp.snd w • e = τ • e; rw [h3]))
    have hfix := hbdry (embed w) hmem_bd
    have hnorm2 : ‖WithLp.snd w • e‖ = WithLp.snd w := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hw.2.1]
    apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simp [G, hfix, embed, p₀])
      (by simp [G, hfix, embed, p₀, hnorm2])
  classical
  let Gt : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) := fun w ↦ if w ∈ K then G w else w - p₀
  have hGt_cont : Continuous Gt := by
    rw [← continuousOn_univ]
    have hunion : K ∪ (interior K)ᶜ = Set.univ := by
      ext w
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hw : w ∈ interior K
      · exact Or.inl (interior_subset hw)
      · exact Or.inr hw
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK_closed isOpen_interior.isClosed_compl
    · exact hG_cont.continuousOn.congr fun w hw ↦ by simp [Gt, hw]
    · refine ((continuous_id.sub (continuous_const (y := p₀))) :
          Continuous fun w : WithLp 2 (Y × ℝ) ↦ w - p₀).continuousOn.congr fun w hw ↦ ?_
      change (if w ∈ K then G w else w - p₀) = w - p₀
      split_ifs with hmem
      · exact hG_frontier w hmem hw
      · rfl
  let P : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) := fun u ↦ Gt (p₀ + u)
  have hP_cont : Continuous P := hGt_cont.comp (continuous_const.add continuous_id)
  let Rbig : ℝ := 2 * τ + 1
  have hτ_pos : 0 < τ := hρ.trans hρτ
  have hRbig_pos : 0 < Rbig := by positivity
  have hp₀_mem : p₀ ∈ K := ⟨by simp [p₀, hτ_pos.le], hρ.le, hρτ.le⟩
  have hnotK_of_norm : ∀ u : WithLp 2 (Y × ℝ), ‖u‖ = Rbig → p₀ + u ∉ K := by
    intro u hu hmem
    have h1 : ‖WithLp.fst u‖ ≤ τ := by
      have h1' : ‖WithLp.fst (p₀ + u)‖ ≤ τ := hmem.1
      have hf : WithLp.fst (p₀ + u) = WithLp.fst u := by simp [p₀]
      rwa [hf] at h1'
    have h2 : |WithLp.snd u| ≤ τ := by
      have hlo : 0 ≤ WithLp.snd (p₀ + u) := hmem.2.1
      have hhi : WithLp.snd (p₀ + u) ≤ τ := hmem.2.2
      have hs : WithLp.snd (p₀ + u) = ρ + WithLp.snd u := by simp [p₀]
      rw [hs] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ‖u‖ ^ 2 ≤ 2 * τ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsq1 : ‖WithLp.fst u‖ ^ 2 ≤ τ ^ 2 := by nlinarith [norm_nonneg (WithLp.fst u)]
      have hsq2 : ‖WithLp.snd u‖ ^ 2 ≤ τ ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (WithLp.snd u)]
      linarith
    rw [hu] at hsq
    nlinarith
  obtain ⟨u, _, hu0⟩ := exists_zero_of_inner_pos_on_sphere hP_cont hRbig_pos fun u hu ↦ by
    have hnot := hnotK_of_norm u hu
    have hPu : P u = u := by simp [P, Gt, hnot]
    rw [hPu, real_inner_self_eq_norm_sq, hu]
    exact sq_pos_of_pos hRbig_pos
  have hw_mem : p₀ + u ∈ K := by
    by_contra hnot
    have hu_eq : u = 0 := by simpa [P, Gt, hnot] using hu0
    rw [hu_eq, add_zero] at hnot
    exact hnot hp₀_mem
  have hGw : G (p₀ + u) = 0 := by simpa [P, Gt, hw_mem] using hu0
  refine ⟨embed (p₀ + u), ⟨hw_mem.1, WithLp.snd (p₀ + u), hw_mem.2.1, hw_mem.2.2, rfl⟩, ?_⟩
  have h1 : WithLp.fst (G (p₀ + u)) = 0 := by rw [hGw]; rfl
  have h2 : WithLp.snd (G (p₀ + u)) = 0 := by rw [hGw]; rfl
  refine ⟨h1, ?_⟩
  change ‖WithLp.snd (h (embed (p₀ + u)))‖ - ρ = 0 at h2
  linarith

end LinkingGeometry

section DeformationFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def unitNormalize (v : V) : V :=
  (1 + ‖v‖ ^ 2)⁻¹ • v

private lemma hasFDerivAt_unitNormalize (v : V) :
    HasFDerivAt (unitNormalize (V := V))
      ((1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V -
        ((2 / (1 + ‖v‖ ^ 2) ^ 2) • innerSL ℝ v).smulRight v) v := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hnorm_sq : HasFDerivAt (fun x : V ↦ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ v) v := by
    have h1 : HasFDerivAt (fun x : V ↦ inner ℝ x x) (2 • innerSL ℝ v) v := by
      have hid : HasFDerivAt (fun x : V ↦ x) (ContinuousLinearMap.id ℝ V) v := hasFDerivAt_id v
      have h := hid.inner ℝ hid
      convert h using 1
      ext w
      simp [two_smul, real_inner_comm]
    have h2 : (fun x : V ↦ 1 + ‖x‖ ^ 2) = (fun x : V ↦ (1 : ℝ) + inner ℝ x x) := by
      ext x
      rw [real_inner_self_eq_norm_sq]
    rw [h2]
    exact h1.const_add (1 : ℝ)
  have hinv : HasFDerivAt (fun x : V ↦ (1 + ‖x‖ ^ 2)⁻¹)
      (-((1 + ‖v‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ v)) v :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hnorm_sq
  have hsmul := hinv.smul (hasFDerivAt_id v)
  have hderiv_eq :
      (1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V -
          ((2 / (1 + ‖v‖ ^ 2) ^ 2) • innerSL ℝ v).smulRight v =
        (1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V +
          (-((1 + ‖v‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ v)).smulRight v := by
    ext w
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    congr 1
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hderiv_eq]
  exact hsmul

private lemma norm_fderiv_unitNormalize_le (v h : V) :
    ‖fderiv ℝ (unitNormalize (V := V)) v h‖ ≤ 2 * ‖h‖ := by
  rw [(hasFDerivAt_unitNormalize v).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  calc
    ‖(1 + ‖v‖ ^ 2)⁻¹ • h - ((2 / (1 + ‖v‖ ^ 2) ^ 2) * inner ℝ v h) • v‖
      ≤ ‖(1 + ‖v‖ ^ 2)⁻¹ • h‖ + ‖((2 / (1 + ‖v‖ ^ 2) ^ 2) * inner ℝ v h) • v‖ :=
        norm_sub_le _ _
    _ = (1 + ‖v‖ ^ 2)⁻¹ * ‖h‖ + (2 / (1 + ‖v‖ ^ 2) ^ 2) * |inner ℝ v h| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), abs_mul,
          abs_of_pos (div_pos two_pos (sq_pos_of_pos hpos)), mul_assoc]
    _ ≤ (1 + ‖v‖ ^ 2)⁻¹ * ‖h‖ + (2 / (1 + ‖v‖ ^ 2) ^ 2) * (‖v‖ * ‖h‖) * ‖v‖ := by
        gcongr
        exact abs_real_inner_le_norm v h
    _ = ((1 + 3 * ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) ^ 2) * ‖h‖ := by
        field_simp [hpos.ne']
        ring
    _ ≤ 2 * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        nlinarith [sq_nonneg (‖v‖ ^ 2)]

private lemma norm_unitNormalize_le (v : V) : ‖unitNormalize v‖ ≤ ‖v‖ / (1 + ‖v‖ ^ 2) := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [unitNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]

theorem exists_deformation_of_norm_grad_ge [CompleteSpace V] {F : V → ℝ} {gF : V → V}
    {L c ε δ : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hδ : 0 < δ)
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF_diff : Differentiable ℝ gF)
    (hgF_bound : ∀ x, ‖fderiv ℝ gF x‖ ≤ L)
    (hgrad_lb : ∀ x, |F x - c| ≤ 2 * ε → δ ≤ ‖gF x‖) :
    ∃ η : V → V, Continuous η ∧
      (∀ x, F x ≤ c - 2 * ε → η x = x) ∧
      (∀ x, F x ≤ c + ε → F (η x) ≤ c - ε) := by
  let ψ : ContDiffBump c := ⟨ε, 2 * ε, hε, by linarith⟩
  have hψ_smooth : ContDiff ℝ (2 : ℕ∞) (ψ : ℝ → ℝ) := ψ.contDiff
  have hψ_diff : Differentiable ℝ (ψ : ℝ → ℝ) := hψ_smooth.differentiable (by norm_num)
  have hψ_deriv_cont : Continuous (deriv (ψ : ℝ → ℝ)) :=
    hψ_smooth.continuous_deriv (by norm_num)
  obtain ⟨Cψ₀, hCψ₀⟩ :=
    (isCompact_closedBall c (2 * ε)).exists_bound_of_continuousOn hψ_deriv_cont.continuousOn
  let Cψ : ℝ := max Cψ₀ 0
  have hCψ_nonneg : 0 ≤ Cψ := le_max_right _ _
  have hψ_deriv_bound : ∀ t : ℝ, ‖deriv (ψ : ℝ → ℝ) t‖ ≤ Cψ := by
    intro t
    by_cases ht : t ∈ closedBall c (2 * ε)
    · exact (hCψ₀ t ht).trans (le_max_left _ _)
    · have hzero : deriv (ψ : ℝ → ℝ) t = 0 := by
        have hopen : IsOpen (closedBall c (2 * ε))ᶜ := isClosed_closedBall.isOpen_compl
        have hev : (ψ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
          filter_upwards [hopen.mem_nhds ht] with s hs
          simp only [mem_compl_iff, mem_closedBall, not_le] at hs
          exact ψ.zero_of_le_dist hs.le
        simpa using hev.deriv_eq
      rw [hzero, norm_zero]
      exact hCψ_nonneg
  let W : V → V := fun x ↦ -(ψ (F x)) • unitNormalize (gF x)
  have hW_diff : Differentiable ℝ W := by
    intro x
    have h1 : DifferentiableAt ℝ (fun y ↦ -(ψ (F y))) x :=
      ((hψ_diff (F x)).comp x (hF x).differentiableAt).neg
    have h2 : DifferentiableAt ℝ (fun y ↦ unitNormalize (gF y)) x :=
      (hasFDerivAt_unitNormalize (gF x)).differentiableAt.comp x (hgF_diff x)
    exact h1.smul h2
  have hW_fderiv_bound : ∀ x, ‖fderiv ℝ W x‖ ≤ Cψ + 2 * L := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hF' : HasFDerivAt F (innerSL ℝ (gF x)) x := hF x
    have hψ' : HasDerivAt (fun t ↦ -(ψ t)) (-(deriv (ψ : ℝ → ℝ) (F x))) (F x) :=
      (hψ_diff (F x)).hasDerivAt.neg
    have h1 : HasFDerivAt (fun y ↦ -(ψ (F y)))
        (-(deriv (ψ : ℝ → ℝ) (F x)) • innerSL ℝ (gF x)) x :=
      hψ'.comp_hasFDerivAt x hF'
    have h2 : HasFDerivAt (fun y ↦ unitNormalize (gF y))
        ((fderiv ℝ (unitNormalize (V := V)) (gF x)).comp (fderiv ℝ gF x)) x :=
      (hasFDerivAt_unitNormalize (gF x)).differentiableAt.hasFDerivAt.comp x
        (hgF_diff x).hasFDerivAt
    have hW' : HasFDerivAt W
        (-(ψ (F x)) • (fderiv ℝ (unitNormalize (V := V)) (gF x)).comp (fderiv ℝ gF x) +
          (-(deriv (ψ : ℝ → ℝ) (F x)) • innerSL ℝ (gF x)).smulRight (unitNormalize (gF x))) x :=
      h1.smul h2
    rw [hW'.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hpos : 0 < 1 + ‖gF x‖ ^ 2 := by positivity
    have hterm1 :
        ‖(-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖ ≤
          Cψ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
      calc
        |deriv (ψ : ℝ → ℝ) (F x)| * |inner ℝ (gF x) h| * ‖unitNormalize (gF x)‖
          ≤ Cψ * (‖gF x‖ * ‖h‖) * (‖gF x‖ / (1 + ‖gF x‖ ^ 2)) := by
            have h1' : |deriv (ψ : ℝ → ℝ) (F x)| ≤ Cψ := by
              simpa [Real.norm_eq_abs] using hψ_deriv_bound (F x)
            have h2' : |inner ℝ (gF x) h| ≤ ‖gF x‖ * ‖h‖ := abs_real_inner_le_norm (gF x) h
            have h3' : ‖unitNormalize (gF x)‖ ≤ ‖gF x‖ / (1 + ‖gF x‖ ^ 2) :=
              norm_unitNormalize_le (gF x)
            gcongr
        _ = Cψ * (‖gF x‖ ^ 2 / (1 + ‖gF x‖ ^ 2)) * ‖h‖ := by ring
        _ ≤ Cψ * 1 * ‖h‖ := by
            have hle : ‖gF x‖ ^ 2 / (1 + ‖gF x‖ ^ 2) ≤ 1 := by
              rw [div_le_one hpos]
              linarith
            gcongr
        _ = Cψ * ‖h‖ := by rw [mul_one]
    have hterm2 :
        ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖ ≤
          2 * L * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ψ.nonneg]
      calc
        ψ (F x) * ‖fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖
          ≤ 1 * (2 * ‖fderiv ℝ gF x h‖) :=
            mul_le_mul ψ.le_one (norm_fderiv_unitNormalize_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 2 * (‖fderiv ℝ gF x‖ * ‖h‖) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left ((fderiv ℝ gF x).le_opNorm h) (by norm_num)
        _ ≤ 2 * (L * ‖h‖) := by
            gcongr
            exact hgF_bound x
        _ = 2 * L * ‖h‖ := by ring
    calc
      ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h) +
          (-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖
        ≤ ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖ +
          ‖(-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖ :=
            norm_add_le _ _
      _ ≤ 2 * L * ‖h‖ + Cψ * ‖h‖ := add_le_add hterm2 hterm1
      _ = (Cψ + 2 * L) * ‖h‖ := by ring
  let K : NNReal := ⟨Cψ + 2 * L, by positivity⟩
  have hW_lip : LipschitzWith K W :=
    lipschitzWith_of_nnNorm_fderiv_le hW_diff fun x ↦ by exact_mod_cast hW_fderiv_bound x
  let T : ℝ := 2 * ε * (1 + δ ^ 2) / δ ^ 2 + 1
  have hT_pos : 0 < T := by positivity
  let η : V → V := fun x ↦ ODE.globalSolution W hW_lip x T
  refine ⟨η, ?_, ?_, ?_⟩
  · exact (ODE.continuous_globalSolution W hW_lip).comp (continuous_const.prodMk continuous_id)
  · intro x hx
    have hψx : ψ (F x) = 0 := by
      refine ψ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hWx : W x = 0 := by simp [W, hψx]
    have hconst : (fun _ : ℝ ↦ x) = ODE.globalSolution W hW_lip x :=
      ODE.eq_globalSolution W hW_lip fun t ↦ by
        simpa [hWx] using hasDerivAt_const t x
    exact (congrFun hconst T).symm
  · intro x hx
    have hderiv_comp : ∀ t : ℝ,
        HasDerivAt (fun s ↦ F (ODE.globalSolution W hW_lip x s))
          (-(ψ (F (ODE.globalSolution W hW_lip x t))) *
            (‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2 /
              (1 + ‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2))) t := by
      intro t
      have hsol := ODE.hasDerivAt_globalSolution W hW_lip x t
      have hcomp := (hF (ODE.globalSolution W hW_lip x t)).comp_hasDerivAt t hsol
      have hval :
          innerSL ℝ (gF (ODE.globalSolution W hW_lip x t))
              (W (ODE.globalSolution W hW_lip x t)) =
            -(ψ (F (ODE.globalSolution W hW_lip x t))) *
              (‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2 /
                (1 + ‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2)) := by
        simp only [innerSL_apply_apply, W, unitNormalize, inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      rw [← hval]
      exact hcomp
    have hanti : Antitone (fun s ↦ F (ODE.globalSolution W hW_lip x s)) := by
      refine antitone_of_deriv_nonpos (fun t ↦ (hderiv_comp t).differentiableAt) fun t ↦ ?_
      rw [(hderiv_comp t).deriv]
      have hnonneg : 0 ≤ ψ (F (ODE.globalSolution W hW_lip x t)) *
          (‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2 /
            (1 + ‖gF (ODE.globalSolution W hW_lip x t)‖ ^ 2)) :=
        mul_nonneg ψ.nonneg (div_nonneg (sq_nonneg _) (by positivity))
      linarith
    by_contra hgt
    push Not at hgt
    have hrate : ∀ t ∈ Icc (0 : ℝ) T,
        deriv (fun s ↦ F (ODE.globalSolution W hW_lip x s)) t ≤ -(δ ^ 2 / (1 + δ ^ 2)) := by
      intro t ⟨ht0, htT⟩
      have hhi : F (ODE.globalSolution W hW_lip x t) ≤ c + ε := by
        have hle := hanti ht0
        dsimp only at hle
        rw [ODE.globalSolution_zero] at hle
        exact hle.trans hx
      have hlo : c - ε ≤ F (ODE.globalSolution W hW_lip x t) :=
        hgt.le.trans (hanti htT)
      have habs : |F (ODE.globalSolution W hW_lip x t) - c| ≤ ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hψ1 : ψ (F (ODE.globalSolution W hW_lip x t)) = 1 :=
        ψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using habs)
      have hg_ge : δ ≤ ‖gF (ODE.globalSolution W hW_lip x t)‖ :=
        hgrad_lb _ (habs.trans (by linarith))
      rw [(hderiv_comp t).deriv, hψ1, neg_one_mul, neg_le_neg_iff]
      set r := ‖gF (ODE.globalSolution W hW_lip x t)‖
      have hr2 : δ ^ 2 ≤ r ^ 2 := by nlinarith
      have hdpos : 0 < 1 + δ ^ 2 := by positivity
      have hrpos : 0 < 1 + r ^ 2 := by positivity
      rw [div_le_div_iff₀ hdpos hrpos]
      nlinarith
    have hdiff_le :
        F (ODE.globalSolution W hW_lip x T) - F (ODE.globalSolution W hW_lip x 0) ≤
          -(δ ^ 2 / (1 + δ ^ 2)) * (T - 0) := by
      have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
        (f := fun s ↦ -(F (ODE.globalSolution W hW_lip x s)))
        (D := Icc 0 T) (C := δ ^ 2 / (1 + δ ^ 2)) (convex_Icc 0 T)
        (fun t _ ↦ ((hderiv_comp t).differentiableAt.neg).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hderiv_comp t).differentiableAt.neg).differentiableWithinAt)
        (fun t ht ↦ by
          have hneg : HasDerivAt (fun s ↦ -(F (ODE.globalSolution W hW_lip x s)))
              (-(deriv (fun s ↦ F (ODE.globalSolution W hW_lip x s)) t)) t :=
            (hderiv_comp t).differentiableAt.hasDerivAt.neg
          rw [hneg.deriv]
          linarith [hrate t (interior_subset ht)])
        0 (left_mem_Icc.mpr hT_pos.le) T (right_mem_Icc.mpr hT_pos.le) hT_pos.le
      linarith
    rw [ODE.globalSolution_zero, sub_zero] at hdiff_le
    have hTmul : (δ ^ 2 / (1 + δ ^ 2)) * T = 2 * ε + δ ^ 2 / (1 + δ ^ 2) := by
      dsimp [T]
      field_simp [hδ.ne']
    have hfrac_pos : 0 < δ ^ 2 / (1 + δ ^ 2) := by positivity
    change F (ODE.globalSolution W hW_lip x T) > c - ε at hgt
    linarith

end DeformationFlow

section LinkingMinimax

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Finite-dimensional Rabinowitz linking theorem:** let $F \colon Y \oplus Z \to. -/
theorem exists_critPt_linkingMinimax
    {e : Z} (he : ‖e‖ = 1) {ρ τ γ L : ℝ}
    (hρ : 0 < ρ) (hρτ : ρ < τ) (hγ : 0 < γ) (hL : 0 ≤ L)
    {F : WithLp 2 (Y × Z) → ℝ} {gF : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF_diff : Differentiable ℝ gF)
    (hgF_bound : ∀ x, ‖fderiv ℝ gF x‖ ≤ L)
    (hGamma : ∀ u ∈ linkingGamma (Y := Y) (Z := Z) ρ, γ ≤ F u)
    (hBdry : ∀ u ∈ linkingSigmaBoundary (Y := Y) e τ, F u ≤ 0)
    (hPS : ∀ c : ℝ, 0 < c → ∀ u : ℕ → WithLp 2 (Y × Z),
      Tendsto (F ∘ u) atTop (𝓝 c) →
      Tendsto (fun k ↦ ‖gF (u k)‖) atTop (𝓝 0) →
      Bornology.IsBounded (Set.range u)) :
    ∃ x : WithLp 2 (Y × Z), gF x = 0 ∧ γ ≤ F x := by
  let cyl : Set (WithLp 2 (Y × Z)) := linkingSigma (Y := Y) e τ
  let bdry : Set (WithLp 2 (Y × Z)) := linkingSigmaBoundary (Y := Y) e τ
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hcyl_comp : IsCompact cyl := isCompact_linkingSigma e
  have hτ_pos : 0 < τ := hρ.trans hρτ
  have hcyl_ne : cyl.Nonempty := linkingSigma_nonempty e hτ_pos.le
  let ℋ : Set (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) :=
    {h | Continuous h ∧ ∀ u ∈ bdry, h u = u}
  let val : (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) → ℝ := fun h ↦ sSup (F '' (h '' cyl))
  have hval_bddAbove : ∀ h ∈ ℋ, BddAbove (F '' (h '' cyl)) := fun h hh ↦
    ((hcyl_comp.image hh.1).image hF_cont).bddAbove
  have hval_ge_γ : ∀ h ∈ ℋ, γ ≤ val h := by
    intro h hh
    obtain ⟨u, hucyl, huΓ⟩ :=
      exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary he hρ hρτ hh.1 hh.2
    exact (hGamma (h u) huΓ).trans
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩)
  let S : Set ℝ := val '' ℋ
  have hS_ne : S.Nonempty := ⟨val id, id, ⟨continuous_id, fun _ _ ↦ rfl⟩, rfl⟩
  have hS_bddBelow : BddBelow S := ⟨γ, by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh⟩
  let c : ℝ := sInf S
  have hc_ge : γ ≤ c := le_csInf hS_ne (by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh)
  have hc_pos : 0 < c := hγ.trans_le hc_ge
  by_contra hnocrit
  push Not at hnocrit
  have hnocrit_c : ∀ x : WithLp 2 (Y × Z), F x = c → gF x ≠ 0 := by
    intro x hFx hg0
    linarith [hnocrit x hg0]
  have hex_eps_delta : ∃ ε > 0, 2 * ε < c ∧
      ∃ δ > 0, ∀ x : WithLp 2 (Y × Z), |F x - c| ≤ 2 * ε → δ ≤ ‖gF x‖ := by
    by_contra hnone
    push Not at hnone
    have hseq : ∀ k : ℕ, ∃ x : WithLp 2 (Y × Z),
        |F x - c| ≤ min (c / 2) (1 / ((k : ℝ) + 1)) ∧ ‖gF x‖ < 1 / ((k : ℝ) + 1) := by
      intro k
      let εk : ℝ := min (c / 4) (1 / (2 * ((k : ℝ) + 1)))
      have hεk_pos : 0 < εk := lt_min (by positivity) (by positivity)
      have h2εk : 2 * εk < c := by
        have hle : εk ≤ c / 4 := min_le_left _ _
        linarith
      obtain ⟨x, hxF, hxg⟩ := hnone εk hεk_pos h2εk (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨x, ?_, hxg⟩
      have hle1 : 2 * εk ≤ c / 2 := by linarith [min_le_left (c / 4) (1 / (2 * ((k : ℝ) + 1)))]
      have hle2 : 2 * εk ≤ 1 / ((k : ℝ) + 1) := by
        have h' : εk ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have heq : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by field_simp [hpos.ne']
        linarith
      exact hxF.trans (le_min hle1 hle2)
    choose u huF hug using hseq
    have hF_lim : Tendsto (F ∘ u) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Function.comp_apply, Real.dist_eq]
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact ((huF k).trans (min_le_right _ _)).trans_lt (hk1.trans_lt hN)
    have hg_lim : Tendsto (fun k ↦ ‖gF (u k)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact lt_trans (lt_of_lt_of_le (hug k) hk1) hN
    have hbdd : Bornology.IsBounded (Set.range u) := hPS c hc_pos u hF_lim hg_lim
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : WithLp 2 (Y × Z))
    obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (Y × Z)) R).tendsto_subseq fun k ↦ hR ⟨k, rfl⟩
    have hFx₀ : F x₀ = c := tendsto_nhds_unique
      ((hF_cont.tendsto x₀).comp hφ_lim) (hF_lim.comp hφ_mono.tendsto_atTop)
    have hgx₀_norm : ‖gF x₀‖ = 0 := tendsto_nhds_unique
      (((continuous_norm.comp hgF_diff.continuous).tendsto x₀).comp hφ_lim)
      (hg_lim.comp hφ_mono.tendsto_atTop)
    exact hnocrit_c x₀ hFx₀ (norm_eq_zero.mp hgx₀_norm)
  obtain ⟨ε, hε, h2εc, δ, hδ, hgrad_lb⟩ := hex_eps_delta
  obtain ⟨η, hη_cont, hη_fix, hη_push⟩ :=
    exists_deformation_of_norm_grad_ge hL hε hδ hF hgF_diff hgF_bound hgrad_lb
  have hex_h : ∃ h ∈ ℋ, val h < c + ε := by
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (show c < c + ε by linarith)
    rcases hyS with ⟨h, hh, rfl⟩
    exact ⟨h, hh, hy_lt⟩
  obtain ⟨h, hh, hval_lt⟩ := hex_h
  have hηh_mem : η ∘ h ∈ ℋ := by
    refine ⟨hη_cont.comp hh.1, fun u hu ↦ ?_⟩
    rw [Function.comp_apply, hh.2 u hu]
    exact hη_fix u ((hBdry u hu).trans (by linarith))
  have hval_le : val (η ∘ h) ≤ c - ε := by
    refine csSup_le ((hcyl_ne.image _).image F) ?_
    rintro _ ⟨_, ⟨u, hucyl, rfl⟩, rfl⟩
    have hFhu : F (h u) ≤ c + ε :=
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩).trans hval_lt.le
    exact hη_push (h u) hFhu
  have hc_le : c ≤ val (η ∘ h) := csInf_le hS_bddBelow ⟨η ∘ h, hηh_mem, rfl⟩
  linarith

end LinkingMinimax

end TauCeti
