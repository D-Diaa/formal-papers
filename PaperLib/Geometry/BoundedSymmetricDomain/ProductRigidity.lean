module

public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraPolydisk

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Rank Monotonicity and Metric Rigidity for Scaled Product Bounded Symmetric Domains

Coordinatewise symmetries on `L²` products of Harish-Chandra domains, zero-curvature
Gauss–orthogonality, rank monotonicity, equal-rank and higher-rank total geodesy, and witnesses.

## Main declarations

* `Complex.piLpSymmetry`, `Complex.fderiv_piLpSymmetry_apply`,
  `Complex.isBiholomorphicOn_piLpSymmetry`, `Complex.fderiv_piLpSymmetry_bijective`,
  `Complex.isHolomorphicIsometryOn_piLpSymmetry`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_iff_piLpSymmetry_origin`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_of_forall_map_zero`.
* `Complex.IsHolomorphicIsometryOn.secondFundForm_zero_and_isBoxOrthogonal_symmetry`,
  `Complex.IsHolomorphicIsometryOn.secondFundForm_zero_and_isBoxOrthogonal`,
  `Complex.IsHolomorphicIsometryOn.holomorphicSecondFundForm_single_of_ne`.
* `Complex.sum_rank_le_of_isHolomorphicIsometryOn`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_of_sum_rank_eq`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_polydisk_of_rank_eq`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_of_forall_two_le_rank`.
* `Complex.exists_equal_rank_isTotallyGeodesic_witness`,
  `Complex.exists_higher_rank_unequal_isTotallyGeodesic_witness`,
  `Complex.exists_unequal_rank_not_isTotallyGeodesic_witness`.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

/-! ### Coordinatewise product symmetries and basepoint normalization -/

private noncomputable def piLpCoordCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] (j : ι) : E j →L[ℂ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := PiLp.single 2 j
      map_add' := fun x y ↦ PiLp.ext fun k ↦
        if hk : k = j then by subst hk; simp else by simp [hk]
      map_smul' := fun c x ↦ PiLp.ext fun k ↦
        if hk : k = j then by subst hk; simp else by simp [hk] }
    1 fun x ↦ by simp [PiLp.norm_single]

private lemma piLpCoordCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] (j : ι) (x : E j) :
    piLpCoordCLM j x = PiLp.single 2 j x := rfl

private lemma piLp_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] (x : PiLp 2 E) :
    x = ∑ j, PiLp.single 2 j (x j) :=
  PiLp.ext fun k ↦ by
    have hk := map_sum (PiLp.proj (𝕜 := ℂ) 2 E k) (fun j ↦ PiLp.single 2 j (x j)) Finset.univ
    rw [show (∑ j, PiLp.single 2 j (x j)) k = ∑ j, (PiLp.single 2 j (x j)) k from hk,
      Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp

private lemma hasFDerivAt_piLpMap {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] (f : ∀ j, E j → E j)
    {U : ∀ j, Set (E j)} (hU : ∀ j, IsOpen (U j)) (hf : ∀ j, DifferentiableOn ℂ (f j) (U j))
    {z : PiLp 2 E} (hz : z ∈ piLpDomain U) :
    ∃ L : PiLp 2 E →L[ℂ] PiLp 2 E,
      HasFDerivAt (fun w : PiLp 2 E ↦ WithLp.toLp 2 fun j ↦ f j (w j)) L z ∧
      ∀ (u : PiLp 2 E) (j : ι), L u j = fderiv ℂ (f j) (z j) (u j) := by
  cases nonempty_fintype ι; classical
  let S (j : ι) := piLpCoordCLM (E := E) j; let P (j : ι) := PiLp.proj (𝕜 := ℂ) 2 E j
  have hdf (j : ι) := (hf j).differentiableAt ((hU j).mem_nhds (mem_piLpDomain_iff.mp hz j))
  let L : PiLp 2 E →L[ℂ] PiLp 2 E := ∑ j : ι, (S j).comp ((fderiv ℂ (f j) (z j)).comp (P j))
  have hsum : HasFDerivAt (fun w : PiLp 2 E ↦ ∑ j : ι, S j (f j (P j w))) L z :=
    HasFDerivAt.fun_sum fun j _ ↦
      (S j).hasFDerivAt.comp z ((hdf j).hasFDerivAt.comp z (P j).hasFDerivAt)
  have hfn : (fun w : PiLp 2 E ↦ ∑ j : ι, S j (f j (P j w))) =
      fun w : PiLp 2 E ↦ WithLp.toLp 2 fun j ↦ f j (w j) :=
    funext fun w ↦ (piLp_eq_sum_single (WithLp.toLp 2 fun j ↦ f j (w j))).symm
  refine ⟨L, hfn ▸ hsum, fun u k ↦ ?_⟩
  have hk := map_sum (P k) (fun j ↦ S j (fderiv ℂ (f j) (z j) (u j))) Finset.univ
  rw [show L u = ∑ j, S j (fderiv ℂ (f j) (z j) (u j)) by simp [L, P],
    show (∑ j, S j (fderiv ℂ (f j) (z j) (u j))) k = ∑ j, (S j (fderiv ℂ (f j) (z j) (u j))) k
      from hk, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [S, piLpCoordCLM_apply, hjk.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp [S, piLpCoordCLM_apply]

section Defs
variable {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- Coordinatewise symmetry `z ↦ (j ↦ (D j).symmetry (a j) (z j))` on `PiLp 2 E`. -/
noncomputable def piLpSymmetry (D : ∀ j, HarishChandraDomain (E j)) (a z : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun j ↦ (D j).symmetry (a j) (z j)

theorem piLpSymmetry_def (D : ∀ j, HarishChandraDomain (E j)) (a z : PiLp 2 E) :
    piLpSymmetry D a z = WithLp.toLp 2 fun j ↦ (D j).symmetry (a j) (z j) := by rfl

@[simp, grind =] theorem piLpSymmetry_apply (D : ∀ j, HarishChandraDomain (E j)) (a z : PiLp 2 E)
    (j : ι) : piLpSymmetry D a z j = (D j).symmetry (a j) (z j) := by rfl

@[simp] theorem piLpSymmetry_self (D : ∀ j, HarishChandraDomain (E j)) {a : PiLp 2 E}
    (ha : a ∈ piLpDomain fun j ↦ (D j).domain) : piLpSymmetry D a a = 0 :=
  PiLp.ext fun j ↦ (D j).symmetry_self (a j) (mem_piLpDomain_iff.mp ha j)

@[simp] theorem piLpSymmetry_zero (D : ∀ j, HarishChandraDomain (E j)) {a : PiLp 2 E}
    (ha : a ∈ piLpDomain fun j ↦ (D j).domain) : piLpSymmetry D a 0 = a :=
  PiLp.ext fun j ↦ (D j).symmetry_zero (a j) (mem_piLpDomain_iff.mp ha j)
end Defs

section FiniteSymmetry
variable {ι : Type*} [Finite ι] {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- Coordinatewise evaluation of `fderiv ℂ (piLpSymmetry D a) z`. -/
theorem fderiv_piLpSymmetry_apply (D : ∀ j, HarishChandraDomain (E j)) {a z : PiLp 2 E}
    (ha : a ∈ piLpDomain fun j ↦ (D j).domain) (hz : z ∈ piLpDomain fun j ↦ (D j).domain)
    (u : PiLp 2 E) (j : ι) :
    fderiv ℂ (piLpSymmetry D a) z u j = fderiv ℂ ((D j).symmetry (a j)) (z j) (u j) := by
  cases nonempty_fintype ι
  obtain ⟨L, hL, hL_app⟩ := hasFDerivAt_piLpMap (fun k ↦ (D k).symmetry (a k))
    (fun k ↦ (D k).isOpen_domain) (fun k ↦ (isBiholomorphicOn_iff.mp
      ((D k).isBiholomorphicOn_symmetry (a k) (mem_piLpDomain_iff.mp ha k))).1) hz
  rw [← funext fun w ↦ (piLpSymmetry_def D a w).symm, hL.fderiv, hL_app]

/-- Bijectivity of `fderiv ℂ (piLpSymmetry D a) z` on `piLpDomain (fun j ↦ (D j).domain)`. -/
theorem fderiv_piLpSymmetry_bijective (D : ∀ j, HarishChandraDomain (E j)) {a z : PiLp 2 E}
    (ha : a ∈ piLpDomain fun j ↦ (D j).domain) (hz : z ∈ piLpDomain fun j ↦ (D j).domain) :
    Bijective (fderiv ℂ (piLpSymmetry D a) z) := by
  cases nonempty_fintype ι
  have hbij (j : ι) :=
    (D j).fderiv_symmetry_bijective (mem_piLpDomain_iff.mp ha j) (mem_piLpDomain_iff.mp hz j)
  refine ⟨fun u v huv ↦ PiLp.ext fun j ↦ (hbij j).injective ?_, fun w ↦ ?_⟩
  · have hj := congrArg (fun p : PiLp 2 E ↦ p j) huv
    rwa [fderiv_piLpSymmetry_apply D ha hz u j, fderiv_piLpSymmetry_apply D ha hz v j] at hj
  · choose u hu using fun j ↦ (hbij j).surjective (w j)
    exact ⟨WithLp.toLp 2 u, PiLp.ext fun j ↦ by rw [fderiv_piLpSymmetry_apply D ha hz _ j, hu j]⟩
end FiniteSymmetry

section FintypeSymmetry
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- `piLpSymmetry D a` is a biholomorphic automorphism of `piLpDomain (fun j ↦ (D j).domain)`. -/
theorem isBiholomorphicOn_piLpSymmetry (D : ∀ j, HarishChandraDomain (E j)) {a : PiLp 2 E}
    (ha : a ∈ piLpDomain fun j ↦ (D j).domain) :
    IsBiholomorphicOn (piLpSymmetry D a) (piLpDomain fun j ↦ (D j).domain)
      (piLpDomain fun j ↦ (D j).domain) := by
  have hsym (j : ι) :=
    isBiholomorphicOn_iff.mp ((D j).isBiholomorphicOn_symmetry (a j) (mem_piLpDomain_iff.mp ha j))
  choose g hgd hleft hright using fun j ↦ (hsym j).2.2
  refine isBiholomorphicOn_iff.mpr ⟨fun z hz ↦ (hasFDerivAt_piLpMap (fun j ↦ (D j).symmetry (a j))
      (fun j ↦ (D j).isOpen_domain) (fun j ↦ (hsym j).1)
      hz).choose_spec.1.differentiableAt.differentiableWithinAt,
    ⟨fun z hz ↦ mem_piLpDomain_iff.mpr fun j ↦ (hsym j).2.1.mapsTo (mem_piLpDomain_iff.mp hz j),
    fun x hx y hy hxy ↦ PiLp.ext fun j ↦ (hsym j).2.1.injOn (mem_piLpDomain_iff.mp hx j)
      (mem_piLpDomain_iff.mp hy j) (by simpa using congrArg (fun p : PiLp 2 E ↦ p j) hxy),
    fun w hw ↦ ?_⟩, fun w ↦ WithLp.toLp 2 fun j ↦ g j (w j),
    fun w hw ↦ (hasFDerivAt_piLpMap g (fun j ↦ (D j).isOpen_domain) hgd
      hw).choose_spec.1.differentiableAt.differentiableWithinAt,
    fun z hz ↦ PiLp.ext fun j ↦ hleft j (mem_piLpDomain_iff.mp hz j),
    fun w hw ↦ PiLp.ext fun j ↦ hright j (mem_piLpDomain_iff.mp hw j)⟩
  choose x hx hxeq using fun j ↦ (hsym j).2.1.surjOn (mem_piLpDomain_iff.mp hw j)
  exact ⟨WithLp.toLp 2 x, mem_piLpDomain_iff.mpr hx, PiLp.ext hxeq⟩

/-- `piLpSymmetry D a` is a holomorphic Kähler isometry of `scaledProductMetric D lam`. -/
theorem isHolomorphicIsometryOn_piLpSymmetry (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ)
    {a : PiLp 2 E} (ha : a ∈ piLpDomain fun j ↦ (D j).domain) :
    IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric D lam)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun j ↦ (D j).domain) (piLpSymmetry D a) := by
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp (isBiholomorphicOn_piLpSymmetry D ha)
  refine isHolomorphicIsometryOn_iff.mpr ⟨hbij.mapsTo, hfd, fun z hz u v ↦ ?_⟩
  rw [scaledProductMetric_apply D lam (hbij.mapsTo hz), scaledProductMetric_apply D lam hz]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((lam j : ℂ) * ·) ?_
  rw [piLpSymmetry_apply, fderiv_piLpSymmetry_apply D ha hz u j,
    fderiv_piLpSymmetry_apply D ha hz v j, (D j).kahlerMetric_def,
    funext (D j).kahlerPotential_def]
  exact (D j).leviForm_potential_symmetry (a j) (mem_piLpDomain_iff.mp ha j)
    (z j) (mem_piLpDomain_iff.mp hz j) (u j) (v j)
end FintypeSymmetry

private lemma isHolomorphicIsometryOn_comp {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [NormedAddCommGroup V₃]
    [NormedSpace ℂ V₃] {g₁ : V₁ → V₁ →ₗ⋆[ℂ] V₁ →ₗ[ℂ] ℂ} {g₂ : V₂ → V₂ →ₗ⋆[ℂ] V₂ →ₗ[ℂ] ℂ}
    {g₃ : V₃ → V₃ →ₗ⋆[ℂ] V₃ →ₗ[ℂ] ℂ} {U₁ : Set V₁} {U₂ : Set V₂} {U₃ : Set V₃}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {f : V₁ → V₂} {g : V₂ → V₃}
    (hf : IsHolomorphicIsometryOn g₁ g₂ U₁ U₂ f) (hg : IsHolomorphicIsometryOn g₂ g₃ U₂ U₃ g) :
    IsHolomorphicIsometryOn g₁ g₃ U₁ U₃ (g ∘ f) := by
  obtain ⟨hfM, hfd, hfm⟩ := isHolomorphicIsometryOn_iff.mp hf
  obtain ⟨hgM, hgd, hgm⟩ := isHolomorphicIsometryOn_iff.mp hg
  refine isHolomorphicIsometryOn_iff.mpr ⟨hgM.comp hfM, hgd.comp hfd hfM, fun z hz u v ↦ ?_⟩
  rw [Function.comp_apply, fderiv_comp z (hgd.differentiableAt (hU₂.mem_nhds (hfM hz)))
    (hfd.differentiableAt (hU₁.mem_nhds hz)), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hgm (f z) (hfM hz), hfm z hz]

private noncomputable abbrev stdPoly (I : Type*) : I → HarishChandraDomain ℂ :=
  fun _ ↦ unitDiskHarishChandraDomain

private lemma unitDisk_kahlerPotential_eq :
    unitDiskHarishChandraDomain.kahlerPotential = fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2) :=
  funext fun w ↦ by
    rw [unitDiskHarishChandraDomain.kahlerPotential_def, unitDiskHarishChandraDomain_genericNorm,
      unitBallGenericNorm_def]; simp [inner_self_eq_norm_sq_to_K, ← ofReal_pow]

private lemma isBoxOrthogonal_of_sum_smul_both {V α β : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : HermitianJordanTriple V) {e₁ : α → V}
    {e₂ : β → V} (he₁ : ∀ a, J.IsUnitTripotent (e₁ a))
    (ho₁ : Pairwise fun a₁ a₂ ↦ J.IsBoxOrthogonal (e₁ a₁) (e₁ a₂))
    (he₂ : ∀ b, J.IsUnitTripotent (e₂ b))
    (ho₂ : Pairwise fun b₁ b₂ ↦ J.IsBoxOrthogonal (e₂ b₁) (e₂ b₂)) {c₁ : α → ℂ} {c₂ : β → ℂ}
    (horth : J.IsBoxOrthogonal (∑ a, c₁ a • e₁ a) (∑ b, c₂ b • e₂ b)) {a : α} {b : β}
    (ha : c₁ a ≠ 0) (hb : c₂ b ≠ 0) : J.IsBoxOrthogonal (e₁ a) (e₂ b) :=
  (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm J _ _).mp
    (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_of_sum_smul J he₂ ho₂
      ((PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm J _ _).mp
        (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_of_sum_smul J he₁ ho₁ horth ha))
      hb)

private lemma holomorphicSecondFundForm_sum_eq_zero {V₁ V₂ α β : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] {Φ₁ : V₁ → ℝ}
    {g₁ : V₁ → V₁ →ₗ⋆[ℂ] V₁ →ₗ[ℂ] ℂ} {U₁ : Set V₁} {Φ₂ : V₂ → ℝ}
    {g₂ : V₂ → V₂ →ₗ⋆[ℂ] V₂ →ₗ[ℂ] ℂ} {U₂ : Set V₂} (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁)
    (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ U₂) {F : V₁ → V₂} (hFM : MapsTo F U₁ U₂)
    (hFd : DifferentiableOn ℂ F U₁) {z : V₁} (hz : z ∈ U₁) (u : α → V₁) (v : β → V₁)
    (huv : ∀ a b, holomorphicSecondFundForm g₁ g₂ F z (u a) (v b) = 0) :
    holomorphicSecondFundForm g₁ g₂ F z (∑ a, u a) (∑ b, v b) = 0 := by
  classical
  have hl (s : Finset α) (y : V₁) (hy : ∀ a, holomorphicSecondFundForm g₁ g₂ F z (u a) y = 0) :
      holomorphicSecondFundForm g₁ g₂ F z (∑ a ∈ s, u a) y = 0 := by
    induction s using Finset.induction_on <;> simp [*, holomorphicSecondFundForm_add_left]
  refine hl Finset.univ _ fun a ↦ ?_
  induction (Finset.univ : Finset β) using Finset.induction_on <;>
    simp [*, holomorphicSecondFundForm_add_right hg₁ hg₂ hFM hFd hz]

private lemma eq_zero_on_ball_of_eventually_deriv_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {φ : ℂ → V}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    (hev : deriv φ =ᶠ[𝓝 0] 0) : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ = 0 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hev (isOpen_ball.mem_nhds h0_mem))
  refine (hφ.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 1).isPreconnected h0_mem
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pos) fun w hw ↦ ?_)
  exact (isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (hφ.mono fun z hz ↦ (hr_sub hz).2)
    (fun z hz ↦ by ext; rw [fderiv_apply_one_eq_deriv, (hr_sub hz).1]; rfl)
    hw (mem_ball_self hr_pos)).trans hφ0

private lemma spin_triple_self_tripotent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : HermitianJordanTriple V) {ea eb u : V} (hea : J.IsUnitTripotent ea)
    (hab : J.IsBoxOrthogonal ea eb) (hu_a : J.triple ea ea u = u) (hu_b : J.triple eb eb u = u)
    (hu_ab : J.triple ea u eb = u) (hu_ubu : J.triple u eb u = (2 : ℂ) • ea) :
    J.triple u u ea = (2 : ℂ) • ea := by
  have hueba : J.triple u eb ea = 0 := (J.triple_symm u eb ea).trans <| by
    rw [← J.boxOp_apply]
    have h0 :=
      PaperLib.Complex.HermitianJordanTriple.IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal
        hea hab
    exact congr($h0 u)
  have horth_uub : J.IsBoxOrthogonal ea (J.triple u u eb) := J.isBoxOrthogonal_iff.mpr <| by
    have hid := J.jordan_triple_id ea ea u u eb
    rw [hu_a, J.isBoxOrthogonal_iff.mp hab, map_zero, add_zero, sub_self] at hid; exact hid
  have ha_uub_b : J.triple ea (J.triple u u eb) eb = 0 := by
    rw [← J.boxOp_apply]
    have h0 :=
      PaperLib.Complex.HermitianJordanTriple.IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal
        hea horth_uub
    exact congr($h0 eb)
  have hid := J.jordan_triple_id u eb ea u eb
  rw [hu_ab, hu_ubu, hueba, J.triple_symm eb u u, ha_uub_b, J.triple_symm u eb eb, hu_b,
    J.triple_symm ea u u] at hid; simpa using hid.symm

private lemma isBoxOrthogonal_spin_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : HermitianJordanTriple V) {ea eb u : V} (hea : J.IsUnitTripotent ea)
    (heb : J.IsUnitTripotent eb) (hab : J.IsBoxOrthogonal ea eb) (hu_a : J.triple ea ea u = u)
    (hu_b : J.triple eb eb u = u) (hu_ab : J.triple ea u eb = u) (hu_aa : J.triple ea u ea = 0)
    (hu_bb : J.triple eb u eb = 0) (hu_uuu : J.triple u u u = (2 : ℂ) • u)
    (hu_uau : J.triple u ea u = (2 : ℂ) • eb) (hu_ubu : J.triple u eb u = (2 : ℂ) • ea)
    {d : ℂ} (hd : starRingEnd ℂ d * d = 1) :
    J.IsBoxOrthogonal (ea + (d ^ 2) • eb + d • u) (ea + (d ^ 2) • eb - d • u) := by
  have hba := (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm J ea eb).mp hab
  have hu_ba := (J.triple_symm eb u ea).trans hu_ab
  have huuea := spin_triple_self_tripotent J hea hab hu_a hu_b hu_ab hu_ubu
  have huueb := spin_triple_self_tripotent J heb hba hu_b hu_a hu_ba hu_uau
  have habz (z : V) : J.triple ea eb z = 0 := by
    rw [← J.boxOp_apply]
    have h0 :=
      PaperLib.Complex.HermitianJordanTriple.IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal
        hea hab
    exact congr($h0 z)
  have hbaz (z : V) : J.triple eb ea z = 0 := by
    rw [← J.boxOp_apply]
    have h0 :=
      PaperLib.Complex.HermitianJordanTriple.IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal
        heb hba
    exact congr($h0 z)
  rw [J.isBoxOrthogonal_iff]
  simp only [map_add, map_sub, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    habz, hbaz, hea.triple_self, heb.triple_self, J.isBoxOrthogonal_iff.mp hab,
    J.isBoxOrthogonal_iff.mp hba, hu_a, hu_b, hu_ab, hu_ba, hu_aa, hu_bb, hu_uuu, hu_uau, hu_ubu,
    huuea, huueb, (J.triple_symm ea u u).trans huuea, (J.triple_symm eb u u).trans huueb,
    (J.triple_symm u ea ea).trans hu_a, (J.triple_symm u ea eb).trans (hbaz u),
    (J.triple_symm u eb ea).trans (habz u), (J.triple_symm u eb eb).trans hu_b,
    smul_zero, add_zero, zero_add, smul_smul, map_pow]
  match_scalars <;> grind

/-! ### Zero-curvature Gauss–orthogonality, rank monotonicity, and metric rigidity -/

section NormalizationAndGauss
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {E₁ : ι₁ → Type*} {E₂ : ι₂ → Type*}
  [∀ j, NormedAddCommGroup (E₁ j)] [∀ j, InnerProductSpace ℂ (E₁ j)]
  [∀ j, FiniteDimensional ℂ (E₁ j)] [∀ l, NormedAddCommGroup (E₂ l)]
  [∀ l, InnerProductSpace ℂ (E₂ l)] [∀ l, FiniteDimensional ℂ (E₂ l)]

/-- Basepoint-symmetry characterization of `IsTotallyGeodesicHolomorphicMapOn`. -/
theorem isTotallyGeodesicHolomorphicMapOn_iff_piLpSymmetry_origin
    (D : ∀ j, HarishChandraDomain (E₁ j)) (Ω : ∀ l, HarishChandraDomain (E₂ l)) {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F) :
    IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F ↔
      ∀ z ∈ piLpDomain fun j ↦ (D j).domain, ∀ w : PiLp 2 E₁,
        holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ)
          (piLpSymmetry Ω (F z) ∘ F ∘ piLpSymmetry D z) 0 w w = 0 := by
  have hg₁ := isKahlerPotentialMetricOn_scaledProductMetric D hlam
  have hg₂ := isKahlerPotentialMetricOn_scaledProductMetric Ω hμ
  obtain ⟨hFM, hFd, -⟩ := isHolomorphicIsometryOn_iff.mp hF
  have h0 := zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain
  have hconj {z : PiLp 2 E₁} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (v : PiLp 2 E₁) :=
    holomorphicSecondFundForm_comp_biholomorphic hg₁ hg₁ hg₂ hg₂
      (isBiholomorphicOn_piLpSymmetry D hz) (isHolomorphicIsometryOn_piLpSymmetry D lam hz)
      hFM hFd (isBiholomorphicOn_piLpSymmetry Ω (hFM hz))
      (isHolomorphicIsometryOn_piLpSymmetry Ω μ (hFM hz)) h0 v v
  refine ⟨fun hTG z hz w ↦ ?_, fun horig ↦ isTotallyGeodesicHolomorphicMapOn_iff.mpr
    ⟨hF, fun z hz u v ↦ (forall_holomorphicSecondFundForm_self_eq_zero_iff hg₁ hg₂ hFM hFd hz).mp
      (fun w ↦ ?_) u v⟩⟩
  · rw [hconj hz w, piLpSymmetry_zero D hz,
      (isTotallyGeodesicHolomorphicMapOn_iff.mp hTG).2 z hz, map_zero]
  · obtain ⟨u', hu'⟩ := (fderiv_piLpSymmetry_bijective D hz h0).surjective w
    have heq := hconj hz u'; rw [horig z hz u', piLpSymmetry_zero D hz, hu'] at heq
    exact (fderiv_piLpSymmetry_bijective Ω (hFM hz) (hFM hz)).injective
      (heq.symm.trans (map_zero _).symm)

/-- Origin-normalization reduction for `IsTotallyGeodesicHolomorphicMapOn`. -/
theorem isTotallyGeodesicHolomorphicMapOn_of_forall_map_zero
    (D : ∀ j, HarishChandraDomain (E₁ j)) (Ω : ∀ l, HarishChandraDomain (E₂ l)) {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    (horig : ∀ G : PiLp 2 E₁ → PiLp 2 E₂,
      IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
        (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) G →
      G 0 = 0 → ∀ w : PiLp 2 E₁,
        holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) G 0 w w =
          0) :
    IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F := by
  rw [isTotallyGeodesicHolomorphicMapOn_iff_piLpSymmetry_origin D Ω hlam hμ hF]
  have hU₁ := isOpen_piLpDomain fun j ↦ (D j).isOpen_domain
  have hU₂ := isOpen_piLpDomain fun l ↦ (Ω l).isOpen_domain
  have hFM := (isHolomorphicIsometryOn_iff.mp hF).1
  refine fun z hz w ↦ horig _ (isHolomorphicIsometryOn_comp hU₁ hU₂
    (isHolomorphicIsometryOn_comp hU₁ hU₁ (isHolomorphicIsometryOn_piLpSymmetry D lam hz) hF)
    (isHolomorphicIsometryOn_piLpSymmetry Ω μ (hFM hz))) ?_ w
  rw [Function.comp_apply, Function.comp_apply, piLpSymmetry_zero D hz,
    piLpSymmetry_self Ω (hFM hz)]

/-- **Zero-curvature Gauss–orthogonality**: vanishing source `kahlerBisectionalCurvature` on
`(u, v)` forces vanishing `holomorphicSecondFundForm` and target-factor box-orthogonality. -/
theorem IsHolomorphicIsometryOn.secondFundForm_zero_and_isBoxOrthogonal_symmetry
    {D : ∀ j, HarishChandraDomain (E₁ j)} {Ω : ∀ l, HarishChandraDomain (E₂ l)} {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    {z : PiLp 2 E₁} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) {u v : PiLp 2 E₁}
    (hcurv : kahlerBisectionalCurvature (scaledProductMetric D lam) z u v = 0) :
    holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) F z u v = 0 ∧
      ∀ l : ι₂, (Ω l).jordan.IsBoxOrthogonal
        (fderiv ℂ ((Ω l).symmetry (F z l)) (F z l) (fderiv ℂ F z u l))
        (fderiv ℂ ((Ω l).symmetry (F z l)) (F z l) (fderiv ℂ F z v l)) := by
  have hFz : F z ∈ piLpDomain fun l ↦ (Ω l).domain := (isHolomorphicIsometryOn_iff.mp hF).1 hz
  have hgauss := hF.re_holomorphicSecondFundForm_self_eq
    (isKahlerPotentialMetricOn_scaledProductMetric D hlam)
    (isKahlerPotentialMetricOn_scaledProductMetric Ω hμ) hz u v
  rw [hcurv, sub_zero] at hgauss
  have hσ_zero : holomorphicSecondFundForm (scaledProductMetric D lam)
      (scaledProductMetric Ω μ) F z u v = 0 := by
    by_contra hne; linarith [kahlerBisectionalCurvature_scaledProductMetric_nonpos Ω hμ hFz
      (fderiv ℂ F z u) (fderiv ℂ F z v), re_scaledProductMetric_pos Ω hμ hFz hne]
  have hsum : ∑ l' : ι₂, -(μ l' * kahlerBisectionalCurvature (Ω l').kahlerMetric (F z l')
      (fderiv ℂ F z u l') (fderiv ℂ F z v l')) = 0 := by
    rw [Finset.sum_neg_distrib, ← kahlerBisectionalCurvature_scaledProductMetric Ω hμ hFz,
      ← hgauss, hσ_zero, map_zero, zero_re, neg_zero]
  refine ⟨hσ_zero, fun l ↦ ?_⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (hμ l').le
      ((Ω l').kahlerBisectionalCurvature_nonpos (mem_piLpDomain_iff.mp hFz l') _ _))).mp
    hsum l (Finset.mem_univ l)
  have hFzl := mem_piLpDomain_iff.mp hFz l
  have hsym_curv := ((Ω l).isBiholomorphicOn_symmetry (F z l) hFzl).kahlerBisectionalCurvature_eq
    (Ω l).isKahlerPotentialMetricOn (Ω l).isKahlerPotentialMetricOn
    ((Ω l).isHolomorphicIsometryOn_symmetry hFzl) hFzl (fderiv ℂ F z u l) (fderiv ℂ F z v l)
  rw [(Ω l).symmetry_self (F z l) hFzl, (Ω l).kahlerBisectionalCurvature_zero,
    (mul_eq_zero.mp (neg_eq_zero.mp hterm)).resolve_left (hμ l).ne', neg_eq_zero] at hsym_curv
  exact (Ω l).jordan.isBoxOrthogonal_iff.mpr
    (((Ω l).jordan.re_inner_triple_self_eq_zero_iff _ _).mp hsym_curv)

/-- Origin-target specialization of zero-curvature Gauss–orthogonality when `F z = 0`. -/
theorem IsHolomorphicIsometryOn.secondFundForm_zero_and_isBoxOrthogonal
    {D : ∀ j, HarishChandraDomain (E₁ j)} {Ω : ∀ l, HarishChandraDomain (E₂ l)} {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    {z : PiLp 2 E₁} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (hFz : F z = 0) {u v : PiLp 2 E₁}
    (hcurv : kahlerBisectionalCurvature (scaledProductMetric D lam) z u v = 0) :
    holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) F z u v = 0 ∧
      ∀ l : ι₂, (Ω l).jordan.IsBoxOrthogonal (fderiv ℂ F z u l) (fderiv ℂ F z v l) := by
  have hσ := (hF.secondFundForm_zero_and_isBoxOrthogonal_symmetry hlam hμ hz hcurv).1
  have hgauss := hF.re_holomorphicSecondFundForm_self_eq
    (isKahlerPotentialMetricOn_scaledProductMetric D hlam)
    (isKahlerPotentialMetricOn_scaledProductMetric Ω hμ) hz u v
  rw [hσ, map_zero, zero_re, hcurv, sub_zero, hFz,
    kahlerBisectionalCurvature_scaledProductMetric_zero Ω hμ, eq_comm, neg_eq_zero] at hgauss
  refine ⟨hσ, fun l ↦ ?_⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
    mul_nonneg (hμ l').le ((Ω l').jordan.re_inner_triple_self_nonneg _ _)).mp
    hgauss l (Finset.mem_univ l)
  exact (Ω l).jordan.isBoxOrthogonal_iff.mpr (((Ω l).jordan.re_inner_triple_self_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp hterm).resolve_left (hμ l).ne'))

/-- **Mixed-factor second fundamental form vanishing** for `j₁ ≠ j₂`. -/
theorem IsHolomorphicIsometryOn.holomorphicSecondFundForm_single_of_ne [DecidableEq ι₁]
    {D : ∀ j, HarishChandraDomain (E₁ j)} {Ω : ∀ l, HarishChandraDomain (E₂ l)} {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    {z : PiLp 2 E₁} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) {j₁ j₂ : ι₁} (hne : j₁ ≠ j₂)
    (u₁ : E₁ j₁) (v₂ : E₁ j₂) :
    holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) F z
      (PiLp.single 2 j₁ u₁) (PiLp.single 2 j₂ v₂) = 0 :=
  (hF.secondFundForm_zero_and_isBoxOrthogonal_symmetry hlam hμ hz
    (kahlerBisectionalCurvature_scaledProductMetric_single_of_ne D hlam hz hne u₁ v₂)).1

private lemma kahlerBisectionalCurvature_single_zero_of_isBoxOrthogonal [DecidableEq ι₁]
    (D : ∀ j, HarishChandraDomain (E₁ j)) {lam : ι₁ → ℝ} (hlam : ∀ j, 0 < lam j) {j : ι₁}
    {p q : E₁ j} (hpq : (D j).jordan.IsBoxOrthogonal p q) :
    kahlerBisectionalCurvature (scaledProductMetric D lam) 0 (PiLp.single 2 j p)
      (PiLp.single 2 j q) = 0 := by
  rw [kahlerBisectionalCurvature_scaledProductMetric_zero D hlam, neg_eq_zero]
  refine Finset.sum_eq_zero fun j' _ ↦ ?_
  if hj : j' = j then subst hj; simp [(D j').jordan.isBoxOrthogonal_iff.mp hpq] else simp [hj]

private lemma isHolomorphicIsometryOn_polydisk_product [DecidableEq ι₁]
    (D : ∀ j, HarishChandraDomain (E₁ j)) (lam : ι₁ → ℝ) (e : ∀ j, Fin (D j).rank → E₁ j)
    (he : ∀ j i, (D j).jordan.IsUnitTripotent (e j i))
    (horth : ∀ j i₁ i₂, i₁ ≠ i₂ → (D j).jordan.IsBoxOrthogonal (e j i₁) (e j i₂)) :
    let I := Σ j : ι₁, Fin (D j).rank
    let Φ : (PiLp 2 fun _ : I ↦ ℂ) →L[ℂ] PiLp 2 E₁ :=
      ∑ α : I, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I ↦ ℂ) α).smulRight (PiLp.single 2 α.1 (e α.1 α.2))
    IsHolomorphicIsometryOn (scaledProductMetric (stdPoly I) fun α ↦ lam α.1)
      (scaledProductMetric D lam) (piLpDomain fun α ↦ (stdPoly I α).domain)
      (piLpDomain fun j ↦ (D j).domain) Φ := by
  intro I Φ
  let lam_p : I → ℝ := fun α ↦ lam α.1; let U_p := piLpDomain fun α ↦ (stdPoly I α).domain
  have hΦ_coord (z : PiLp 2 fun _ : I ↦ ℂ) (j : ι₁) :
      Φ z j = ∑ i : Fin (D j).rank, z ⟨j, i⟩ • e j i := by
    have hj := map_sum (PiLp.proj (𝕜 := ℂ) 2 E₁ j)
      (fun α : I ↦ z α • PiLp.single 2 α.1 (e α.1 α.2)) Finset.univ
    rw [show Φ z = ∑ α : I, z α • PiLp.single 2 α.1 (e α.1 α.2) by simp [Φ],
      show (∑ α : I, z α • PiLp.single 2 α.1 (e α.1 α.2)) j =
        ∑ α : I, (z α • PiLp.single 2 α.1 (e α.1 α.2)) j from hj, Fintype.sum_sigma,
      Finset.sum_eq_single j (fun k _ hkj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hkj.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
  have hM : MapsTo Φ U_p (piLpDomain fun j ↦ (D j).domain) := fun z hz ↦
    mem_piLpDomain_iff.mpr fun j ↦ hΦ_coord z j ▸
      (D j).sum_smul_mem_domain_of_isUnitTripotent (he j) (horth j) fun i ↦
        mem_ball_zero_iff.mp (by simpa [U_p] using mem_piLpDomain_iff.mp hz ⟨j, i⟩)
  have hpot (w : PiLp 2 fun _ : I ↦ ℂ) (hw : w ∈ U_p) :
      scaledProductPotential D lam (Φ w) = scaledProductPotential (stdPoly I) lam_p w := by
    rw [scaledProductPotential_def, scaledProductPotential_def]
    have hj_pot (j : ι₁) : lam j * (D j).kahlerPotential (Φ w j) =
        ∑ i : Fin (D j).rank, lam j * unitDiskHarishChandraDomain.kahlerPotential (w ⟨j, i⟩) := by
      have hwi (i : Fin (D j).rank) : 0 < 1 - ‖w ⟨j, i⟩‖ ^ 2 := by
        nlinarith [norm_nonneg (w ⟨j, i⟩),
          mem_ball_zero_iff.mp (by simpa [U_p] using mem_piLpDomain_iff.mp hw ⟨j, i⟩)]
      have hg := (D j).genericNorm_sum_isUnitTripotent (e j) (he j) (horth j)
        (fun i ↦ w ⟨j, i⟩) (fun i ↦ w ⟨j, i⟩)
      have hpr : (∏ i : Fin (D j).rank, (1 - w ⟨j, i⟩ * starRingEnd ℂ (w ⟨j, i⟩))) =
          ((∏ i : Fin (D j).rank, (1 - ‖w ⟨j, i⟩‖ ^ 2) : ℝ) : ℂ) := by
        rw [ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_conj']; push_cast; rfl
      rw [(D j).kahlerPotential_def, hΦ_coord w j, hg, hpr, ofReal_re,
        Real.log_prod fun i _ ↦ (hwi i).ne', ← Finset.sum_neg_distrib, Finset.mul_sum,
        unitDisk_kahlerPotential_eq]
    simp_rw [hj_pot]
    exact (Fintype.sum_sigma (f := fun α : I ↦ lam_p α * (stdPoly I α).kahlerPotential (w α))).symm
  refine isHolomorphicIsometryOn_iff.mpr ⟨hM, Φ.differentiable.differentiableOn, fun z hz u v ↦ ?_⟩
  have hev : scaledProductPotential (stdPoly I) lam_p =ᶠ[𝓝 z] (scaledProductPotential D lam ∘ Φ) :=
    by filter_upwards [(isOpen_piLpDomain fun α ↦ (stdPoly I α).isOpen_domain).mem_nhds hz]
      with w hw; exact (hpot w hw).symm
  have hcd : ContDiffAt ℝ 2 (scaledProductPotential D lam) (Φ z) :=
    ((contDiffOn_scaledProductPotential D lam).contDiffAt
      ((isOpen_piLpDomain fun j ↦ (D j).isOpen_domain).mem_nhds (hM hz))).of_le le_top
  rw [scaledProductMetric_def, scaledProductMetric_def,
    congr($(TauCeti.leviForm_congr_of_eventuallyEq hev) u v),
    TauCeti.leviForm_comp_apply hcd (Φ.contDiff.contDiffAt.of_le le_top), Φ.fderiv]

private lemma polydisk_card_le_and_origin_single_factor {I : Type*} [Fintype I] [DecidableEq I]
    {lam_p : I → ℝ} (hlam_p : ∀ α, 0 < lam_p α) {Ω : ∀ l, HarishChandraDomain (E₂ l)}
    {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {K : (PiLp 2 fun _ : I ↦ ℂ) → PiLp 2 E₂}
    (hK : IsHolomorphicIsometryOn (scaledProductMetric (stdPoly I) lam_p) (scaledProductMetric Ω μ)
      (piLpDomain fun α ↦ (stdPoly I α).domain) (piLpDomain fun l ↦ (Ω l).domain) K)
    (hK0 : K 0 = 0) :
    Fintype.card I ≤ ∑ l, (Ω l).rank ∧
      (Fintype.card I = ∑ l, (Ω l).rank → ∀ α : I,
        ∃ (l₀ : ι₂) (f₀ : E₂ l₀) (s₀ : ℝ), 0 < s₀ ∧ (Ω l₀).jordan.IsUnitTripotent f₀ ∧
          fderiv ℂ K 0 (PiLp.single 2 α 1) l₀ = (s₀ : ℂ) • f₀ ∧
          ∀ l ≠ l₀, fderiv ℂ K 0 (PiLp.single 2 α 1) l = 0) := by
  let δ (β : I) : PiLp 2 fun _ : I ↦ ℂ := PiLp.single 2 β 1
  have h0_p := zero_mem_piLpDomain fun _ : I ↦ unitDiskHarishChandraDomain.zero_mem_domain
  have hδ_ne (β : I) : δ β ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℂ))
    (by simpa [δ] using congrArg (fun x : PiLp 2 (fun _ : I ↦ ℂ) ↦ x β) h0)
  have hd_ne (β : I) : fderiv ℂ K 0 (δ β) ≠ 0 := fun h0 ↦ hδ_ne β <|
    (hK.fderiv_injective h0_p fun v hv ↦ re_scaledProductMetric_pos (stdPoly I) hlam_p h0_p hv)
      (h0.trans (map_zero _).symm)
  classical
  let T (β : I) : Finset ι₂ := Finset.univ.filter fun l ↦ fderiv ℂ K 0 (δ β) l ≠ 0
  let S (l : ι₂) : Finset I := Finset.univ.filter fun β ↦ fderiv ℂ K 0 (δ β) l ≠ 0
  have hT_ge (β : I) : 1 ≤ (T β).card := Finset.one_le_card.mpr <| by
    by_contra hall; rw [Finset.not_nonempty_iff_eq_empty] at hall
    exact hd_ne β (PiLp.ext fun l ↦ by
      by_contra hl
      exact Finset.notMem_empty l (hall ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩))
  have hpair_orth {β γ : I} (hne : β ≠ γ) (l : ι₂) :=
    (hK.secondFundForm_zero_and_isBoxOrthogonal hlam_p hμ h0_p hK0
      (kahlerBisectionalCurvature_scaledProductMetric_single_of_ne (stdPoly I) hlam_p h0_p
        hne 1 1)).2 l
  choose f s hf hfo hs_nn hfeq _ using fun (β : I) (l : ι₂) ↦
    (Ω l).exists_spectral_frame (fderiv ℂ K 0 (δ β) l)
  have hex_b (l : ι₂) (x : S l) : ∃ b : Fin (Ω l).rank, s x.1 l b ≠ 0 := by
    by_contra hall; push Not at hall
    exact (Finset.mem_filter.mp x.2).2 (by rw [hfeq x.1 l]; simp [hall])
  choose b_idx hb_idx using hex_b
  have hcross {l : ι₂} {β γ : I} (hne : β ≠ γ) {b₁ b₂ : Fin (Ω l).rank}
      (hb₁ : s β l b₁ ≠ 0) (hb₂ : s γ l b₂ ≠ 0) :
      (Ω l).jordan.IsBoxOrthogonal (f β l b₁) (f γ l b₂) := by
    have ho := hpair_orth hne l; rw [hfeq β l, hfeq γ l] at ho
    exact isBoxOrthogonal_of_sum_smul_both (Ω l).jordan (hf β l) (fun x y hxy ↦ hfo β l x y hxy)
      (hf γ l) (fun x y hxy ↦ hfo γ l x y hxy) ho (ofReal_ne_zero.mpr hb₁) (ofReal_ne_zero.mpr hb₂)
  have hS_le (l : ι₂) : (S l).card ≤ (Ω l).rank := by
    let σ := (S l).equivFin.symm
    exact (Ω l).card_le_rank_of_isUnitTripotent (fun m ↦ f (σ m).1 l (b_idx l (σ m)))
      (fun m ↦ hf _ l _) fun m₁ m₂ hm ↦
        hcross (fun h ↦ hm (σ.injective (Subtype.ext h))) (hb_idx l (σ m₁)) (hb_idx l (σ m₂))
  have hsum_TS : ∑ β : I, (T β).card = ∑ l : ι₂, (S l).card := by
    simp only [T, S, Finset.card_filter]; exact Finset.sum_comm
  refine ⟨by calc Fintype.card I = ∑ _ : I, 1 := by simp
    _ ≤ ∑ β : I, (T β).card := Finset.sum_le_sum fun β _ ↦ hT_ge β
    _ = ∑ l : ι₂, (S l).card := hsum_TS
    _ ≤ ∑ l : ι₂, (Ω l).rank := Finset.sum_le_sum fun l _ ↦ hS_le l, fun hcard α ↦ ?_⟩
  have hsum_T_eq : ∑ β : I, (T β).card = ∑ _ : I, 1 := le_antisymm
    (hsum_TS.trans_le ((Finset.sum_le_sum fun l _ ↦ hS_le l).trans_eq (by simp [← hcard])))
    (Finset.sum_le_sum fun β _ ↦ hT_ge β)
  have hT_one : (T α).card = 1 :=
    ((Finset.sum_eq_sum_iff_of_le fun β _ ↦ hT_ge β).mp hsum_T_eq.symm α (Finset.mem_univ α)).symm
  have hS_eq (l : ι₂) : (S l).card = (Ω l).rank :=
    (Finset.sum_eq_sum_iff_of_le fun l' _ ↦ hS_le l').mp
      (hsum_TS.symm.trans (hsum_T_eq.trans (by simp [hcard]))) l (Finset.mem_univ l)
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hT_one
  have hl₀_mem : l₀ ∈ T α := hl₀ ▸ Finset.mem_singleton_self l₀
  have hα_mem : α ∈ S l₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ α, (Finset.mem_filter.mp hl₀_mem).2⟩
  have hl_zero (l : ι₂) (hl : l ≠ l₀) : fderiv ℂ K 0 (δ α) l = 0 := by
    by_contra hnz
    exact hl (Finset.mem_singleton.mp (hl₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, hnz⟩))
  let x₀ : S l₀ := ⟨α, hα_mem⟩; let b₀ : Fin (Ω l₀).rank := b_idx l₀ x₀
  have hs_zero (b : Fin (Ω l₀).rank) (hb : b ≠ b₀) : s α l₀ b = 0 := by
    by_contra hsb
    let σ := (S l₀).equivFin.symm
    let g : Fin ((S l₀).card + 1) → E₂ l₀ :=
      Fin.lastCases (f α l₀ b) fun m ↦ f (σ m).1 l₀ (b_idx l₀ (σ m))
    have hlc (m : Fin (S l₀).card) :
        (Ω l₀).jordan.IsBoxOrthogonal (f α l₀ b) (f (σ m).1 l₀ (b_idx l₀ (σ m))) :=
      if hαm : (σ m).1 = α then by rw [show σ m = x₀ from Subtype.ext hαm]; exact hfo α l₀ b b₀ hb
      else hcross (Ne.symm hαm) hsb (hb_idx l₀ (σ m))
    have hg_ut (m : Fin ((S l₀).card + 1)) : (Ω l₀).jordan.IsUnitTripotent (g m) :=
      Fin.lastCases (by simpa [g] using hf α l₀ b)
        (fun k ↦ by simpa [g] using hf (σ k).1 l₀ (b_idx l₀ (σ k))) m
    have hg_orth (m₁ m₂ : Fin ((S l₀).card + 1)) (hm : m₁ ≠ m₂) :
        (Ω l₀).jordan.IsBoxOrthogonal (g m₁) (g m₂) := by
      induction m₁ using Fin.lastCases <;> induction m₂ using Fin.lastCases
      · exact (hm rfl).elim
      · simpa [g] using hlc _
      · simpa [g] using
          (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm (Ω l₀).jordan _ _).mp (hlc _)
      · simpa [g] using hcross (fun h ↦ hm (congrArg Fin.castSucc (σ.injective (Subtype.ext h))))
          (hb_idx l₀ (σ _)) (hb_idx l₀ (σ _))
    have := (Ω l₀).card_le_rank_of_isUnitTripotent g hg_ut hg_orth; have := hS_eq l₀; omega
  refine ⟨l₀, f α l₀ b₀, s α l₀ b₀,
    lt_of_le_of_ne (hs_nn α l₀ b₀) (Ne.symm (hb_idx l₀ x₀)), hf α l₀ b₀, ?_, hl_zero⟩
  rw [hfeq α l₀, Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hs_zero b hb])
    (fun h ↦ (h (Finset.mem_univ b₀)).elim)]

/-- **Rank monotonicity for scaled product bounded symmetric domains**: every holomorphic isometric
immersion `F` from `(D, lam)` into `(Ω, μ)` satisfies `∑ j, (D j).rank ≤ ∑ l, (Ω l).rank`. -/
theorem sum_rank_le_of_isHolomorphicIsometryOn
    (D : ∀ j, HarishChandraDomain (E₁ j)) (Ω : ∀ l, HarishChandraDomain (E₂ l)) {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F) :
    ∑ j, (D j).rank ≤ ∑ l, (Ω l).rank := by
  classical
  have hF0_mem : F 0 ∈ piLpDomain fun l ↦ (Ω l).domain :=
    (isHolomorphicIsometryOn_iff.mp hF).1 (zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain)
  choose e _ he horth _ _ _ using fun j ↦ (D j).exists_spectral_frame 0
  let I := Σ j : ι₁, Fin (D j).rank
  have hUp := isOpen_piLpDomain fun α ↦ (stdPoly I α).isOpen_domain
  let Φ : (PiLp 2 fun _ : I ↦ ℂ) →L[ℂ] PiLp 2 E₁ :=
    ∑ α : I, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I ↦ ℂ) α).smulRight (PiLp.single 2 α.1 (e α.1 α.2))
  have hK := isHolomorphicIsometryOn_comp hUp (isOpen_piLpDomain fun l ↦ (Ω l).isOpen_domain)
    (isHolomorphicIsometryOn_comp hUp (isOpen_piLpDomain fun j ↦ (D j).isOpen_domain)
      (isHolomorphicIsometryOn_polydisk_product D lam e he horth) hF)
    (isHolomorphicIsometryOn_piLpSymmetry Ω μ hF0_mem)
  have hK0 : (piLpSymmetry Ω (F 0) ∘ F ∘ Φ) 0 = 0 := by
    rw [Function.comp_apply, Function.comp_apply, map_zero, piLpSymmetry_self Ω hF0_mem]
  simpa [I] using (polydisk_card_le_and_origin_single_factor (fun α : I ↦ hlam α.1) hμ hK hK0).1

private lemma polydisk_slice_chan_mok {I : Type*} [Fintype I] [DecidableEq I] {lam_p : I → ℝ}
    (hlam_p : ∀ α, 0 < lam_p α) {Ω : ∀ l, HarishChandraDomain (E₂ l)} {μ : ι₂ → ℝ}
    (hμ : ∀ l, 0 < μ l) {H : (PiLp 2 fun _ : I ↦ ℂ) → PiLp 2 E₂}
    (hH : IsHolomorphicIsometryOn (scaledProductMetric (stdPoly I) lam_p) (scaledProductMetric Ω μ)
      (piLpDomain fun α ↦ (stdPoly I α).domain) (piLpDomain fun l ↦ (Ω l).domain) H)
    (hH0 : H 0 = 0) (hcard : Fintype.card I = ∑ l, (Ω l).rank) (α : I) :
    ∃ (l₀ : ι₂) (f₀ : E₂ l₀) (s₀ : ℝ) (d : ℕ),
      1 ≤ d ∧ lam_p α / μ l₀ = (d : ℝ) ∧ 0 < s₀ ∧ (Ω l₀).jordan.IsUnitTripotent f₀ ∧
      fderiv ℂ H 0 (PiLp.single 2 α 1) l₀ = (s₀ : ℂ) • f₀ ∧
      ∀ l ≠ l₀, fderiv ℂ H 0 (PiLp.single 2 α 1) l = 0 := by
  obtain ⟨l₀, f₀, s₀, hs₀, hf₀, hH_l₀, hH_ne⟩ :=
    (polydisk_card_le_and_origin_single_factor hlam_p hμ hH hH0).2 hcard α
  obtain ⟨hHM, hHd, hHm⟩ := isHolomorphicIsometryOn_iff.mp hH
  let δ (β : I) : PiLp 2 fun _ : I ↦ ℂ := PiLp.single 2 β 1
  let ι_α : ℂ →L[ℂ] PiLp 2 fun _ : I ↦ ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (δ α)
  have hUp_open := isOpen_piLpDomain fun β ↦ (stdPoly I β).isOpen_domain
  have hU₂_open := isOpen_piLpDomain fun l ↦ (Ω l).isOpen_domain
  have h0_p := zero_mem_piLpDomain fun _ : I ↦ unitDiskHarishChandraDomain.zero_mem_domain
  have hιM : MapsTo ι_α (Metric.ball (0 : ℂ) 1) (piLpDomain fun β ↦ (stdPoly I β).domain) :=
    fun ζ hζ ↦ mem_piLpDomain_iff.mpr fun β ↦
      if hβ : β = α then by subst hβ; simpa [ι_α, δ] using hζ else by simp [ι_α, δ, hβ]
  let φ (l : ι₂) : ℂ → E₂ l := fun ζ ↦ H (ι_α ζ) l
  have hφ_diff (l : ι₂) : DifferentiableOn ℂ (φ l) (Metric.ball (0 : ℂ) 1) :=
    (PiLp.proj (𝕜 := ℂ) 2 E₂ l).differentiable.comp_differentiableOn
      (hHd.comp ι_α.differentiable.differentiableOn hιM)
  have hφ_deriv (l : ι₂) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
      deriv (φ l) ζ = fderiv ℂ H (ι_α ζ) (δ α) l := by
    let P := PiLp.proj (𝕜 := ℂ) 2 E₂ l
    have hdfH := hHd.differentiableAt (hUp_open.mem_nhds (hιM hζ))
    rw [← fderiv_apply_one_eq_deriv, show φ l = (P ∘ H) ∘ ι_α from rfl,
      fderiv_comp ζ (P.differentiableAt.comp (ι_α ζ) hdfH) ι_α.differentiableAt,
      fderiv_comp (ι_α ζ) P.differentiableAt hdfH, P.fderiv, ι_α.fderiv]; simp [P, ι_α]
  have hsingle (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
      ∃ l_ζ : ι₂, ∀ l ≠ l_ζ, deriv (φ l) ζ = 0 := by
    let w := ι_α ζ; have hw := hιM hζ
    have hKw_iso := isHolomorphicIsometryOn_comp hUp_open hU₂_open
      (isHolomorphicIsometryOn_comp hUp_open hUp_open
        (isHolomorphicIsometryOn_piLpSymmetry (stdPoly I) lam_p hw) hH)
      (isHolomorphicIsometryOn_piLpSymmetry Ω μ (hHM hw))
    have hKw0 : (piLpSymmetry Ω (H w) ∘ H ∘ piLpSymmetry (stdPoly I) w) 0 = 0 := by
      rw [Function.comp_apply, Function.comp_apply, piLpSymmetry_zero (stdPoly I) hw,
        piLpSymmetry_self Ω (hHM hw)]
    obtain ⟨l_ζ, -, -, -, -, -, hl_ζ⟩ :=
      (polydisk_card_le_and_origin_single_factor hlam_p hμ hKw_iso hKw0).2 hcard α
    refine ⟨l_ζ, fun l hl ↦ ?_⟩
    let c_ζ : ℂ := fderiv ℂ (unitDiskHarishChandraDomain.symmetry ζ) 0 1
    have hc_ne : c_ζ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℂ)) <|
      (unitDiskHarishChandraDomain.fderiv_symmetry_bijective (by simpa using hζ)
        unitDiskHarishChandraDomain.zero_mem_domain).injective (h0.trans (map_zero _).symm)
    have hsym_p : fderiv ℂ (piLpSymmetry (stdPoly I) w) 0 (δ α) = c_ζ • δ α := PiLp.ext fun β ↦ by
      rw [fderiv_piLpSymmetry_apply (stdPoly I) hw h0_p (δ α) β]
      if hβ : β = α then subst hβ; simp [ι_α, δ, c_ζ] else simp [δ, hβ]
    have hd_p := (isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_piLpSymmetry (stdPoly I) hw)).1.differentiableAt (hUp_open.mem_nhds h0_p)
    have hd_H := hHd.differentiableAt (hUp_open.mem_nhds hw)
    have hd_Ω := (isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_piLpSymmetry Ω (hHM hw))).1.differentiableAt (hU₂_open.mem_nhds (hHM hw))
    have hKw_app : fderiv ℂ ((piLpSymmetry Ω (H w) ∘ H) ∘ piLpSymmetry (stdPoly I) w) 0
        (δ α) l = 0 := hl_ζ l hl
    rw [fderiv_comp 0 ((piLpSymmetry_zero (stdPoly I) hw).symm ▸ (hd_Ω.comp w hd_H)) hd_p,
      ContinuousLinearMap.comp_apply, piLpSymmetry_zero (stdPoly I) hw, hsym_p, map_smul,
      fderiv_comp w hd_Ω hd_H, ContinuousLinearMap.comp_apply, PiLp.smul_apply,
      fderiv_piLpSymmetry_apply Ω (hHM hw) (hHM hw), smul_eq_zero] at hKw_app
    exact hφ_deriv l hζ ▸ ((Ω l).fderiv_symmetry_bijective (mem_piLpDomain_iff.mp (hHM hw) l)
      (mem_piLpDomain_iff.mp (hHM hw) l)).injective
      ((hKw_app.resolve_left hc_ne).trans (map_zero _).symm)
  have hd0_ne : deriv (φ l₀) 0 ≠ 0 := by
    rw [hφ_deriv l₀ (mem_ball_self zero_lt_one), map_zero, hH_l₀]
    exact smul_ne_zero (ofReal_ne_zero.mpr hs₀.ne') hf₀.ne_zero
  have hcont_d :=
    (((hφ_diff l₀).analyticOnNhd isOpen_ball).deriv 0 (mem_ball_self zero_lt_one)).continuousAt
  have hφ_zero (l : ι₂) (hl : l ≠ l₀) (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : φ l ζ = 0 := by
    refine eq_zero_on_ball_of_eventually_deriv_eq_zero (hφ_diff l) (by simp [φ, hH0]) ?_ ζ hζ
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) zero_lt_one),
      hcont_d.eventually_ne hd0_ne] with ξ hξ hne_l₀
    obtain ⟨l_ξ, hl_ξ⟩ := hsingle ξ hξ
    exact hl_ξ l ((by by_contra h; exact hne_l₀ (hl_ξ l₀ h) : l₀ = l_ξ) ▸ hl)
  have hlevi (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
      TauCeti.leviForm (fun w ↦ -Real.log ((Ω l₀).genericNorm (φ l₀ w) (φ l₀ w)).re) ζ =
        (lam_p α / μ l₀) • TauCeti.leviForm (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) ζ := by
    let F_s : ℂ → PiLp 2 E₂ := H ∘ ι_α
    have hFs_cd : ContDiffAt ℂ 2 F_s ζ := (((hHd.comp ι_α.differentiable.differentiableOn
      hιM).analyticOnNhd isOpen_ball ζ hζ).contDiffAt).of_le le_top
    have hpot_cd : ContDiffAt ℝ 2 (scaledProductPotential Ω μ) (F_s ζ) :=
      ((contDiffOn_scaledProductPotential Ω μ).contDiffAt
        (hU₂_open.mem_nhds (hHM (hιM hζ)))).of_le le_top
    have hev_pot : (scaledProductPotential Ω μ ∘ F_s) =ᶠ[𝓝 ζ]
        ((μ l₀) • fun w ↦ -Real.log ((Ω l₀).genericNorm (φ l₀ w) (φ l₀ w)).re) := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
      rw [Function.comp_apply, scaledProductPotential_def, Finset.sum_eq_single l₀
        (fun l _ hl ↦ by have h0w : H (ι_α w) l = 0 := hφ_zero l hl w hw; simp [F_s, h0w])
        (fun h ↦ (h (Finset.mem_univ l₀)).elim), (Ω l₀).kahlerPotential_def]; rfl
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    have h1 := congr($((TauCeti.leviForm_congr_of_eventuallyEq hev_pot).trans
      (TauCeti.leviForm_smul (μ l₀) _ ζ)) u v)
    have h2 := TauCeti.leviForm_comp_apply hpot_cd hFs_cd u v
    have hdfH := hHd.differentiableAt (hUp_open.mem_nhds (hιM hζ))
    have hfd_Fs (c : ℂ) : fderiv ℂ F_s ζ c = fderiv ℂ H (ι_α ζ) (ι_α c) := by
      rw [fderiv_comp ζ hdfH ι_α.differentiableAt, ContinuousLinearMap.comp_apply, ι_α.fderiv]
    rw [← scaledProductMetric_def, show F_s ζ = H (ι_α ζ) from rfl, hfd_Fs u, hfd_Fs v,
      hHm (ι_α ζ) (hιM hζ), scaledProductMetric_apply (stdPoly I) lam_p (hιM hζ),
      Finset.sum_eq_single α (fun β _ hβ ↦ by simp [ι_α, δ, hβ])
        (fun h ↦ (h (Finset.mem_univ α)).elim)] at h2
    simp only [LinearMap.smul_apply, real_smul, ofReal_div]
    rw [div_mul_eq_mul_div, eq_div_iff (ofReal_ne_zero.mpr (hμ l₀).ne'), mul_comm _ (μ l₀ : ℂ)]
    simpa [ι_α, δ, HarishChandraDomain.kahlerMetric_def, unitDisk_kahlerPotential_eq] using
      h1.symm.trans h2
  obtain ⟨d, hd1, hd_eq⟩ := exists_nat_eq_of_leviForm_neg_log_sesquiPolynomial
    (Ω l₀).isSesquiPolynomial_genericNorm (hφ_diff l₀) (by simp [φ, hH0])
    (fun ζ hζ ↦ (Ω l₀).re_genericNorm_pos _ (mem_piLpDomain_iff.mp (hHM (hιM hζ)) l₀))
    (div_pos (hlam_p α) (hμ l₀)) hlevi
  exact ⟨l₀, f₀, s₀, d, hd1, hd_eq, hs₀, hf₀, hH_l₀, hH_ne⟩

/-- **Equal-rank total geodesy for scaled product bounded symmetric domains**: every holomorphic
isometric immersion `F` between scaled products of equal total rank is totally geodesic. -/
theorem isTotallyGeodesicHolomorphicMapOn_of_sum_rank_eq
    (D : ∀ j, HarishChandraDomain (E₁ j)) (Ω : ∀ l, HarishChandraDomain (E₂ l)) {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    (hrank : ∑ j, (D j).rank = ∑ l, (Ω l).rank) :
    IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F := by
  refine isTotallyGeodesicHolomorphicMapOn_of_forall_map_zero D Ω hlam hμ hF fun G hG hG0 w ↦ ?_
  classical
  have hg₁ := isKahlerPotentialMetricOn_scaledProductMetric D hlam
  have hg₂ := isKahlerPotentialMetricOn_scaledProductMetric Ω hμ
  obtain ⟨hGM, hGd, hGm⟩ := isHolomorphicIsometryOn_iff.mp hG
  have h0₁ := zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain
  have h0₂ := zero_mem_piLpDomain fun l ↦ (Ω l).zero_mem_domain
  choose e t he horth _ hweq _ using fun j ↦ (D j).exists_spectral_frame (w j)
  let I := Σ j : ι₁, Fin (D j).rank; let ε (α : I) : PiLp 2 E₁ := PiLp.single 2 α.1 (e α.1 α.2)
  let Φ : (PiLp 2 fun _ : I ↦ ℂ) →L[ℂ] PiLp 2 E₁ :=
    ∑ α : I, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I ↦ ℂ) α).smulRight (ε α)
  have hH_iso := isHolomorphicIsometryOn_comp
    (isOpen_piLpDomain fun α ↦ (stdPoly I α).isOpen_domain)
    (isOpen_piLpDomain fun j ↦ (D j).isOpen_domain)
    (isHolomorphicIsometryOn_polydisk_product D lam e he horth) hG
  have hH0 : (G ∘ Φ) 0 = 0 := by rw [Function.comp_apply, map_zero, hG0]
  have hbasis (α β : I) :
      holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) G 0
        (ε α) (ε β) = 0 := by
    by_cases hαβ : α = β
    · subst hαβ
      obtain ⟨l₀, f₀, s₀, d, hd1, hd_eq, hs₀, hf₀, hH_l₀, hH_ne⟩ :=
        polydisk_slice_chan_mok (fun γ : I ↦ hlam γ.1) hμ hH_iso hH0 (by simp [I, hrank]) α
      have hΦ_δ : Φ (PiLp.single 2 α 1) = ε α := by
        simp only [Φ, sum_apply, ContinuousLinearMap.smulRight_apply]
        rw [Finset.sum_eq_single α (fun γ _ hγ ↦ by simp [hγ.symm])
          (fun h ↦ (h (Finset.mem_univ α)).elim)]; simp
      have hfd_eq : fderiv ℂ (G ∘ Φ) 0 (PiLp.single 2 α 1) = fderiv ℂ G 0 (ε α) := by
        rw [fderiv_comp 0 (hGd.differentiableAt ((isOpen_piLpDomain fun j ↦
          (D j).isOpen_domain).mem_nhds (by simpa using h0₁))) Φ.differentiableAt,
          ContinuousLinearMap.comp_apply, Φ.fderiv, map_zero, hΦ_δ]
      rw [hfd_eq] at hH_l₀ hH_ne
      have hm0 : μ l₀ * s₀ ^ 2 = lam α.1 := by
        have hm := congrArg Complex.re (hGm 0 h0₁ (ε α) (ε α))
        rw [hG0, scaledProductMetric_zero, scaledProductMetric_zero, Finset.sum_eq_single l₀
          (fun l _ hl ↦ by simp [hH_ne l hl]) (fun h ↦ (h (Finset.mem_univ l₀)).elim),
          Finset.sum_eq_single α.1 (fun j _ hj ↦ by simp [ε, hj])
            (fun h ↦ (h (Finset.mem_univ α.1)).elim), hH_l₀] at hm
        simpa [ε, inner_self_eq_norm_sq_to_K, norm_smul, abs_of_pos hs₀,
          hf₀.norm_eq_one, (he α.1 α.2).norm_eq_one, sq] using hm
      have hR_D : kahlerBisectionalCurvature (scaledProductMetric D lam) 0 (ε α) (ε α) =
          -2 * lam α.1 := by
        rw [kahlerBisectionalCurvature_scaledProductMetric D hlam h0₁, Finset.sum_eq_single α.1
          (fun j _ hj ↦ by simp [ε, hj]) (fun h ↦ (h (Finset.mem_univ α.1)).elim)]
        simpa [ε, (D α.1).kahlerBisectionalCurvature_zero_unitTripotent (he α.1 α.2)] using
          mul_comm (lam α.1) (-2)
      have hR_Ω : kahlerBisectionalCurvature (scaledProductMetric Ω μ) 0
          (fderiv ℂ G 0 (ε α)) (fderiv ℂ G 0 (ε α)) = -2 * μ l₀ * s₀ ^ 4 := by
        rw [kahlerBisectionalCurvature_scaledProductMetric_zero Ω hμ, Finset.sum_eq_single l₀
          (fun l _ hl ↦ by simp [hH_ne l hl]) (fun h ↦ (h (Finset.mem_univ l₀)).elim), hH_l₀]
        simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, conj_ofReal, hf₀.triple_self,
          inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hf₀.norm_eq_one]
        norm_num; ring
      have hgauss := hG.re_holomorphicSecondFundForm_self_eq hg₁ hg₂ h0₁ (ε α) (ε α)
      rw [hG0, hR_Ω, hR_D] at hgauss
      have hs₀_sq : s₀ ^ 2 = (d : ℝ) := by rw [← hd_eq, ← hm0, mul_div_cancel_left₀ _ (hμ l₀).ne']
      have hμ_s4 : μ l₀ * s₀ ^ 4 = lam α.1 * (d : ℝ) := by
        linear_combination s₀ ^ 2 * hm0 + lam α.1 * hs₀_sq
      by_contra hne
      have hd_lt : (d : ℝ) < 1 := by nlinarith [re_scaledProductMetric_pos Ω hμ h0₂ hne, hlam α.1]
      have : d < 1 := by exact_mod_cast hd_lt
      omega
    · have hcurv : kahlerBisectionalCurvature (scaledProductMetric D lam) 0 (ε α) (ε β) = 0 := by
        rcases α with ⟨j₁, i₁⟩; rcases β with ⟨j₂, i₂⟩
        if hj : j₁ = j₂ then
          subst hj; exact kahlerBisectionalCurvature_single_zero_of_isBoxOrthogonal D hlam
            (horth j₁ i₁ i₂ fun hi ↦ hαβ (Sigma.ext rfl (heq_of_eq hi)))
        else exact kahlerBisectionalCurvature_scaledProductMetric_single_of_ne D hlam h0₁ hj _ _
      exact (hG.secondFundForm_zero_and_isBoxOrthogonal hlam hμ h0₁ hG0 hcurv).1
  rw [show w = ∑ α : I, (t α.1 α.2 : ℂ) • ε α by
    conv_lhs => rw [piLp_eq_sum_single w]
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hweq j, ← piLpCoordCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (piLpCoordCLM j).map_smul (t j i : ℂ) (e j i)]
  exact holomorphicSecondFundForm_sum_eq_zero hg₁ hg₂ hGM hGd h0₁ _ _ fun α β ↦ by
    rw [holomorphicSecondFundForm_smul_left, holomorphicSecondFundForm_smul_right, hbasis α β,
      smul_zero, smul_zero]

/-- **Higher-rank metric rigidity**: if every source factor `D j` is irreducible of rank `≥ 2`,
then every holomorphic isometric immersion `F` from `(D, lam)` into `(Ω, μ)` is totally geodesic. -/
theorem isTotallyGeodesicHolomorphicMapOn_of_forall_two_le_rank
    (D : ∀ j, HarishChandraDomain (E₁ j)) (Ω : ∀ l, HarishChandraDomain (E₂ l))
    (hD : ∀ j, (D j).IsIrreducible) (hrk : ∀ j, 2 ≤ (D j).rank) {lam : ι₁ → ℝ}
    (hlam : ∀ j, 0 < lam j) {μ : ι₂ → ℝ} (hμ : ∀ l, 0 < μ l) {F : PiLp 2 E₁ → PiLp 2 E₂}
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F) :
    IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric D lam) (scaledProductMetric Ω μ)
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F := by
  refine isTotallyGeodesicHolomorphicMapOn_of_forall_map_zero D Ω hlam hμ hF fun G hG hG0 w ↦ ?_
  classical
  have hg₁ := isKahlerPotentialMetricOn_scaledProductMetric D hlam
  have hg₂ := isKahlerPotentialMetricOn_scaledProductMetric Ω hμ
  obtain ⟨hGM, hGd, -⟩ := isHolomorphicIsometryOn_iff.mp hG
  have h0₁ := zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain
  have hfactor (j : ι₁) (x₀ : E₁ j) :
      holomorphicSecondFundForm (scaledProductMetric D lam) (scaledProductMetric Ω μ) G 0
        (PiLp.single 2 j x₀) (PiLp.single 2 j x₀) = 0 := by
    obtain ⟨e, t, he, horth, -, hx₀, -⟩ := (D j).exists_spectral_frame x₀
    let B (x y : E₁ j) : PiLp 2 E₂ := holomorphicSecondFundForm (scaledProductMetric D lam)
      (scaledProductMetric Ω μ) G 0 (PiLp.single 2 j x) (PiLp.single 2 j y)
    have hB_symm (x y) : B x y = B y x := holomorphicSecondFundForm_symm hg₁ hg₂ hGM hGd h0₁ _ _
    have hB_add_l (x₁ x₂ y) : B (x₁ + x₂) y = B x₁ y + B x₂ y := by
      dsimp only [B]; rw [← piLpCoordCLM_apply, map_add, holomorphicSecondFundForm_add_left]; rfl
    have hB_add_r (x y₁ y₂) : B x (y₁ + y₂) = B x y₁ + B x y₂ := by
      rw [hB_symm, hB_add_l, hB_symm y₁ x, hB_symm y₂ x]
    have hB_smul_l (c : ℂ) (x y) : B (c • x) y = c • B x y := by
      dsimp only [B]; rw [← piLpCoordCLM_apply, map_smul, holomorphicSecondFundForm_smul_left]; rfl
    have hB_smul_r (c : ℂ) (x y) : B x (c • y) = c • B x y := by rw [hB_symm, hB_smul_l, hB_symm]
    have hB_diff (x y) : B (x + y) (x - y) = B x x - B y y := by
      rw [show x - y = x + (-1 : ℂ) • y by module, hB_add_l, hB_add_r, hB_add_r, hB_smul_r,
        hB_smul_r, hB_symm y x]; module
    have hB_orth {x y : E₁ j} (hxy : (D j).jordan.IsBoxOrthogonal x y) : B x y = 0 :=
      (hG.secondFundForm_zero_and_isBoxOrthogonal hlam hμ h0₁ hG0
        (kahlerBisectionalCurvature_single_zero_of_isBoxOrthogonal D hlam hxy)).1
    have hB_basis (a b : Fin (D j).rank) : B (e a) (e b) = 0 := by
      by_cases hab : a = b
      · subst hab
        obtain ⟨b, hab⟩ : ∃ b : Fin (D j).rank, a ≠ b :=
          if ha0 : a.val = 0 then ⟨⟨1, hrk j⟩, fun h ↦ by simp [h] at ha0⟩
          else ⟨⟨0, lt_of_lt_of_le zero_lt_two (hrk j)⟩, fun h ↦ ha0 (by simp [h])⟩
        obtain ⟨u, hu_a, hu_b, hu_ab, hu_aa, hu_bb, hu_uuu, hu_uau, hu_ubu⟩ :=
          (D j).isIrreducible_iff.mp (hD j) e he horth a b hab
        have hB_ab : B (e a) (e b) = 0 := hB_orth (horth a b hab)
        have hspin_eq {d : ℂ} (hd : starRingEnd ℂ d * d = 1) :
            B (e a) (e a) + (d ^ 4) • B (e b) (e b) - (d ^ 2) • B u u = 0 := by
          have h0 := hB_orth (isBoxOrthogonal_spin_pair (D j).jordan (he a) (he b)
            (horth a b hab) hu_a hu_b hu_ab hu_aa hu_bb hu_uuu hu_uau hu_ubu hd)
          rw [hB_diff (e a + (d ^ 2) • e b) (d • u), hB_add_l, hB_add_r, hB_add_r,
            hB_smul_l, hB_smul_r, hB_smul_r, hB_symm (e b) (e a), hB_ab, hB_smul_l, hB_smul_r,
            hB_smul_l, smul_zero, add_zero, zero_add, smul_smul, smul_smul, ← pow_add, ← sq] at h0
          exact h0
        let ω : ℂ := (1 + I) / (Real.sqrt 2 : ℂ)
        have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
        have hω_norm : starRingEnd ℂ ω * ω = 1 := by
          dsimp only [ω]; rw [map_div₀, map_add, map_one, conj_I, conj_ofReal, div_mul_div_comm,
            ← sq, hsq2, div_eq_one_iff_eq two_ne_zero]; linear_combination -1 * I_sq
        have hω2 : ω ^ 2 = I := by
          dsimp only [ω]; rw [div_pow, hsq2, div_eq_iff two_ne_zero]; linear_combination I_sq
        have hω4 : ω ^ 4 = -1 := by rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring, hω2, I_sq]
        have eq1 := hspin_eq (d := 1) (by simp); have eq2 := hspin_eq (d := I) (by simp)
        have eq3 := hω4 ▸ hω2 ▸ hspin_eq hω_norm
        have h4a : (4 : ℂ) • B (e a) (e a) =
            (1 - I) • (B (e a) (e a) + ((1 : ℂ) ^ 4) • B (e b) (e b) - ((1 : ℂ) ^ 2) • B u u) +
            (1 + I) • (B (e a) (e a) + (I ^ 4) • B (e b) (e b) - (I ^ 2) • B u u) +
            (2 : ℂ) • (B (e a) (e a) + (-1 : ℂ) • B (e b) (e b) - I • B u u) := by
          (match_scalars <;> norm_num [I_sq]); ring
        rw [eq1, eq2, eq3, smul_zero, smul_zero, smul_zero, add_zero, add_zero] at h4a
        exact (smul_eq_zero.mp h4a).resolve_left (by norm_num)
      · exact hB_orth (horth a b hab)
    rw [show PiLp.single 2 j x₀ = ∑ a, PiLp.single 2 j ((t a : ℂ) • e a) by
      rw [hx₀, ← piLpCoordCLM_apply, map_sum]; rfl]
    exact holomorphicSecondFundForm_sum_eq_zero hg₁ hg₂ hGM hGd h0₁ _ _ fun a b ↦ by
      change B ((t a : ℂ) • e a) ((t b : ℂ) • e b) = 0
      rw [hB_smul_l, hB_smul_r, hB_basis a b, smul_zero, smul_zero]
  rw [piLp_eq_sum_single w]
  exact holomorphicSecondFundForm_sum_eq_zero hg₁ hg₂ hGM hGd h0₁ _ _ fun j k ↦
    if hjk : j = k then hjk ▸ hfactor j (w j)
    else hG.holomorphicSecondFundForm_single_of_ne hlam hμ h0₁ hjk (w j) (w k)
end NormalizationAndGauss

/-! ### Polydisk equal-rank specialization and sharpness witnesses -/

/-- **Equal-rank polydisk total geodesy**: every holomorphic isometric immersion of the standard
`r`-polydisk into a Harish-Chandra domain `Ω` of rank `Ω.rank = r` is totally geodesic. -/
theorem isTotallyGeodesicHolomorphicMapOn_polydisk_of_rank_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : HarishChandraDomain E) {r : ℕ} (hr : Ω.rank = r) {F : (PiLp 2 fun _ : Fin r ↦ ℂ) → E}
    (hF : IsHolomorphicIsometryOn
      (scaledProductMetric (standardPolydiskHarishChandraFamily r) fun _ ↦ 1) Ω.kahlerMetric
      (piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily r i).domain) Ω.domain F) :
    IsTotallyGeodesicHolomorphicMapOn
      (scaledProductMetric (standardPolydiskHarishChandraFamily r) fun _ ↦ 1) Ω.kahlerMetric
      (piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily r i).domain) Ω.domain F := by
  let fam := standardPolydiskHarishChandraFamily r; let Ω₁ : Fin 1 → _ := fun _ ↦ Ω
  have h1 : ∀ l : Fin 1, (0 : ℝ) < (fun _ ↦ 1) l := fun _ ↦ one_pos
  have hSF_iso := isHolomorphicIsometryOn_comp
    (isOpen_piLpDomain fun i ↦ (fam i).isOpen_domain) Ω.isOpen_domain hF
    (isTotallyGeodesicHolomorphicMapOn_iff.mp
      (isTotallyGeodesicHolomorphicMapOn_piLp_single Ω₁ h1 (j := (0 : Fin 1)) rfl)).1
  have hSF_tg := isTotallyGeodesicHolomorphicMapOn_of_sum_rank_eq fam Ω₁
    (fun _ ↦ one_pos) h1 hSF_iso (by simp [fam, Ω₁, hr])
  let P : (PiLp 2 fun _ : Fin 1 ↦ E) →L[ℂ] E := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 ↦ E) 0
  have hP_tg : IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric Ω₁ fun _ ↦ 1) Ω.kahlerMetric
      (piLpDomain fun l ↦ (Ω₁ l).domain) Ω.domain P := by
    refine isTotallyGeodesicHolomorphicMapOn_iff.mpr ⟨isHolomorphicIsometryOn_iff.mpr
      ⟨fun w hw ↦ mem_piLpDomain_iff.mp hw 0, P.differentiable.differentiableOn, fun w hw u v ↦ ?_⟩,
      fun w hw u v ↦ ?_⟩
    · rw [P.fderiv, scaledProductMetric_apply Ω₁ (fun _ ↦ 1) hw, Fin.sum_univ_one]; simp [P, Ω₁]
    · have h2f : fderiv ℂ (fderiv ℂ (P : (PiLp 2 fun _ : Fin 1 ↦ E) → E)) w u v = 0 := by
        rw [show fderiv ℂ (P : (PiLp 2 fun _ : Fin 1 ↦ E) → E) = fun _ ↦ P from
          funext fun _ ↦ P.fderiv]; simp
      rw [holomorphicSecondFundForm_def, h2f, zero_add, P.fderiv]
      exact sub_eq_zero.mpr (kahlerChristoffel_scaledProductMetric_apply Ω₁ h1 hw u v 0).symm
  have hcomp := hSF_tg.comp (isOpen_piLpDomain fun i ↦ (fam i).isOpen_domain)
    (isOpen_piLpDomain fun l ↦ (Ω₁ l).isOpen_domain) hP_tg
  rwa [show (P : (PiLp 2 fun _ : Fin 1 ↦ E) → E) ∘ (PiLp.single 2 (0 : Fin 1) ∘ F) = F by
    ext z; simp [P]] at hcomp

/-- Non-vacuity witness for equal-rank product rigidity on the bidisk (`∑ rank = 2`). -/
theorem exists_equal_rank_isTotallyGeodesic_witness :
    ∃ (D : Fin 2 → HarishChandraDomain ℂ) (Ω : Fin 2 → HarishChandraDomain ℂ)
      (F : (PiLp 2 fun _ : Fin 2 ↦ ℂ) → PiLp 2 fun _ : Fin 2 ↦ ℂ),
      F ≠ id ∧ ∑ j, (D j).rank = ∑ l, (Ω l).rank ∧
      IsHolomorphicIsometryOn (scaledProductMetric D fun _ ↦ 1) (scaledProductMetric Ω fun _ ↦ 1)
        (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F ∧
      IsTotallyGeodesicHolomorphicMapOn (scaledProductMetric D fun _ ↦ 1)
        (scaledProductMetric Ω fun _ ↦ 1)
        (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F := by
  let D := standardPolydiskHarishChandraFamily 2
  let a : PiLp 2 fun _ : Fin 2 ↦ ℂ := WithLp.toLp 2 fun _ ↦ (2⁻¹ : ℂ)
  have ha : a ∈ piLpDomain fun j ↦ (D j).domain :=
    mem_piLpDomain_iff.mpr fun _ ↦ by simp [a, D]; norm_num
  have hiso := isHolomorphicIsometryOn_piLpSymmetry D (fun _ ↦ 1) ha
  refine ⟨D, D, piLpSymmetry D a, fun h ↦ ?_, rfl, hiso,
    isTotallyGeodesicHolomorphicMapOn_of_sum_rank_eq D D (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      hiso rfl⟩
  have h0 := congrArg (fun x : PiLp 2 fun _ : Fin 2 ↦ ℂ ↦ x 0) (congrFun h 0)
  rw [piLpSymmetry_zero D ha] at h0; norm_num [a] at h0

/-- Non-vacuity witness for higher-rank unequal-rank rigidity (`2 < 3`). -/
theorem exists_higher_rank_unequal_isTotallyGeodesic_witness :
    ∃ (Ω : Fin 2 → HarishChandraDomain (EuclideanSpace ℂ (Fin 2 × Fin 2)))
      (F : EuclideanSpace ℂ (Fin 2 × Fin 2) →
        PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2 × Fin 2)),
      matrixTwoHarishChandraDomain.IsIrreducible ∧ 2 ≤ matrixTwoHarishChandraDomain.rank ∧
      matrixTwoHarishChandraDomain.rank < ∑ l, (Ω l).rank ∧
      IsTotallyGeodesicHolomorphicMapOn matrixTwoHarishChandraDomain.kahlerMetric
        (scaledProductMetric Ω fun _ ↦ 1) matrixTwoHarishChandraDomain.domain
        (piLpDomain fun l ↦ (Ω l).domain) F := by
  let Ω : Fin 2 → HarishChandraDomain (EuclideanSpace ℂ (Fin 2 × Fin 2)) :=
    ![matrixTwoHarishChandraDomain, unitBallHarishChandraDomain (EuclideanSpace ℂ (Fin 2 × Fin 2))]
  refine ⟨Ω, PiLp.single (β := fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2 × Fin 2)) 2 0,
    isIrreducible_matrixTwoHarishChandraDomain, by simp, by simp [Ω, Fin.sum_univ_two], ?_⟩
  simpa [Ω] using isTotallyGeodesicHolomorphicMapOn_piLp_single Ω (fun _ ↦ one_pos) (j := 0) rfl

/-- Sharpness witness for unequal-rank rank-`1` sources (`1 < 2`) via Mok's embedding. -/
theorem exists_unequal_rank_not_isTotallyGeodesic_witness :
    ∃ F : ℂ → EuclideanSpace ℂ (Fin 2 × Fin 2),
      unitDiskHarishChandraDomain.rank < matrixTwoHarishChandraDomain.rank ∧
      IsHolomorphicIsometryOn unitDiskHarishChandraDomain.kahlerMetric
        matrixTwoHarishChandraDomain.kahlerMetric unitDiskHarishChandraDomain.domain
        matrixTwoHarishChandraDomain.domain F ∧
      ¬ IsTotallyGeodesicHolomorphicMapOn unitDiskHarishChandraDomain.kahlerMetric
        matrixTwoHarishChandraDomain.kahlerMetric unitDiskHarishChandraDomain.domain
        matrixTwoHarishChandraDomain.domain F := by
  refine ⟨mokNonstandardDiskToMatrixTwo, by simp, isHolomorphicIsometryOn_iff.mpr
    ⟨fun z hz ↦ matrixTwoHarishChandraDomain_domain.symm ▸
        mokNonstandardDiskToMatrixTwo_mem_matrixTwoBall (by simpa using hz),
      differentiable_mokNonstandardDiskToMatrixTwo.differentiableOn, fun z hz u v ↦ ?_⟩,
    fun htg ↦ fderiv_fderiv_mokNonstandardDiskToMatrixTwo_zero_ne_zero ?_⟩
  · have hp1 : matrixTwoHarishChandraDomain.kahlerPotential = matrixTwoPotential := funext fun _ ↦
      by simp [HarishChandraDomain.kahlerPotential_def, matrixTwoPotential_def,
        re_matrixTwoGenericNorm_self]
    have hp2 : unitDiskHarishChandraDomain.kahlerPotential = unitBallPotential :=
      funext fun w ↦ by rw [unitDisk_kahlerPotential_eq, unitBallPotential_def]
    simpa [HarishChandraDomain.kahlerMetric_def, hp1, hp2] using
      leviForm_matrixTwoPotential_mokNonstandardDiskToMatrixTwo (by simpa using hz) u v
  · have hσ := (isTotallyGeodesicHolomorphicMapOn_iff.mp htg).2 0
      unitDiskHarishChandraDomain.zero_mem_domain 1 1
    rwa [holomorphicSecondFundForm_at_origin mokNonstandardDiskToMatrixTwo_zero
      unitDiskHarishChandraDomain.kahlerMetric_neg matrixTwoHarishChandraDomain.kahlerMetric_neg]
      at hσ

end Complex
end
