module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Equivariant Periodic Solutions: Planar and Spatial-Symmetry Curve Constructions

This module constructs smooth ($C^\infty$) $H$-equivariant periodic embedded curves in the regular
locus $\mathrm{Fix}(K) \setminus L_K$ avoiding all $\Gamma \setminus H$-translates in the pure
spatial-symmetry regime ($H = K$, $\dim \mathrm{Fix}(K) \ge 2$) and the two-dimensional normalizer
regime ($H = N_\Gamma(K) \neq K$, $\dim \mathrm{Fix}(K) = 2$), together with reusable cyclic
quotient generator and normalizer isometry restriction tools, formalized under standard Lean
axioms.

## Main declarations

* `PaperLib.Dynamics.cyclic_quotient_generator`: lifts a generator of a nontrivial finite cyclic
  quotient $H / K$ to a coset representative $h_0 \in H \setminus K$ of minimal coset order $m \ge
  2$.
* `PaperLib.Dynamics.resIsometry`, `PaperLib.Dynamics.resIsometry_def`,
  `PaperLib.Dynamics.resIsometry_apply`, `PaperLib.Dynamics.resIsometry_symm_apply`,
  `PaperLib.Dynamics.resIsometry_pow`, `PaperLib.Dynamics.resIsometry_zpow`: linear isometry
  equivalence induced on $\mathrm{Fix}(K)$ by an element of $N_\Gamma(K)$ when $\Gamma$ acts by
  isometries.
* `PaperLib.Dynamics.exists_equivariant_periodic_curve_eq`: constructs a small embedded Euclidean
  circle in $\mathrm{Fix}(K) \setminus L_K$ when $H = K$ and $\dim \mathrm{Fix}(K) \ge 2$.
* `PaperLib.Dynamics.exists_equivariant_periodic_curve_dim_two`: constructs a centered
  $H$-equivariant embedded circle in $\mathrm{Fix}(K) \setminus \{0\}$ when $\dim \mathrm{Fix}(K) =
  2$ and $H = N_\Gamma(K) \neq K$.
-/

public section

namespace PaperLib.Dynamics

open scoped ContDiff Topology

section PlanarCurve

private lemma isOpen_regW_local {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    IsOpen {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcompl : ({w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K})ᶜ =
      ⋃ γ ∈ Finset.univ.filter (· ∉ K), {w : fixedSubspace ρ K | ρ γ w.1 = w.1} := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, mem_singularSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_fixedSubspace_iff ρ K w.1).mp w.2, h⟩⟩
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun γ _ ↦
    isClosed_eq ((ρ γ).continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_subtype_val

private lemma subtypeVal_image_connectedComponentIn_regW_local {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Representation ℝ Γ V} {K : Subgroup Γ}
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K) :
    Subtype.val '' connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K}
        ⟨x₀, hx₀.1⟩ = connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
  let regW : Set (fixedSubspace ρ K) := {w | w.1 ∉ singularSet ρ K}
  let regV : Set V := fixedSubspaceSet ρ K \ singularSet ρ K
  let p₀ : fixedSubspace ρ K := ⟨x₀, hx₀.1⟩
  have himg_reg : Subtype.val '' regW = regV := by
    ext y
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨w.2, hw⟩, fun ⟨hy1, hy2⟩ ↦ ⟨⟨y, hy1⟩, hy2, rfl⟩⟩
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · have hsub := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
      (show p₀ ∈ regW from hx₀.2)
    rwa [himg_reg] at hsub
  · have hyV : y ∈ regV := connectedComponentIn_subset regV x₀ hy
    let f : fixedSubspace ρ K → V := Subtype.val
    have himg_eq : f '' (f ⁻¹' connectedComponentIn regV x₀) = connectedComponentIn regV x₀ :=
      Set.image_preimage_eq_iff.mpr fun z hz ↦
        ⟨⟨z, (connectedComponentIn_subset regV x₀ hz).1⟩, rfl⟩
    have hpre : IsPreconnected (f ⁻¹' connectedComponentIn regV x₀) :=
      (Topology.IsInducing.subtypeVal (Y := V)).isPreconnected_image.mp (by
        change IsPreconnected (f '' (f ⁻¹' connectedComponentIn regV x₀))
        rw [himg_eq]
        exact isPreconnected_connectedComponentIn)
    exact ⟨⟨y, hyV.1⟩, hpre.subset_connectedComponentIn
      (show p₀ ∈ f ⁻¹' connectedComponentIn regV x₀ from mem_connectedComponentIn hx₀)
      (fun _ hw ↦ (connectedComponentIn_subset regV x₀ hw).2) hy, rfl⟩

private lemma normalizer_mem_of_normal_subgroupOf {Γ : Type*} [Group Γ] {K H : Subgroup Γ}
    (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal) {h : Γ} (hh : h ∈ H) :
    h ∈ Subgroup.normalizer (K : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  exact ⟨fun hk ↦ by simpa [Subgroup.mem_subgroupOf] using hnorm.conj_mem ⟨k, hKH hk⟩ hk ⟨h, hh⟩,
    fun hk ↦ by simpa [Subgroup.mem_subgroupOf, mul_assoc] using
      hnorm.conj_mem ⟨h * k * h⁻¹, hKH hk⟩ hk ⟨h⁻¹, H.inv_mem hh⟩⟩

private lemma mem_normalizer_of_rho_eq {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ Γ V} {K : Subgroup Γ} {u v : V}
    (hu : u ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    (hv : v ∈ fixedSubspaceSet ρ K \ singularSet ρ K) {γ : Γ} (hγ : ρ γ u = v) :
    γ ∈ Subgroup.normalizer (K : Set Γ) := by
  have hstab : ∀ x ∈ fixedSubspaceSet ρ K \ singularSet ρ K, ∀ g : Γ, ρ g x = x ↔ g ∈ K :=
    fun x hx g ↦ ⟨fun hg ↦ by
        by_contra hgK
        exact hx.2 ((mem_singularSet_iff ρ K x).mpr
          ⟨(mem_fixedSubspaceSet_iff ρ K x).mp hx.1, g, hgK, hg⟩),
      fun hg ↦ (mem_fixedSubspaceSet_iff ρ K x).mp hx.1 g hg⟩
  have hinv : ρ γ⁻¹ (ρ γ u) = u := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · intro hk
    rw [← hstab v hv, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, ← hγ, hinv,
      (hstab u hu k).mpr hk, hγ]
  · intro hk
    have hk' := (hstab v hv _).mpr hk
    rw [← hγ, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hinv] at hk'
    have h1 := congrArg (ρ γ⁻¹) hk'
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, hinv] at h1
    exact (hstab u hu k).mp h1

/-- If `K` is a proper normal subgroup of `H` in a finite group `Γ` and the quotient `H / K` is
cyclic, then there exist `m ≥ 2` and `h₀ ∈ H \ K` with `h₀ ^ m ∈ K`, `h₀ ^ j ∉ K` for all
`0 < j < m`, and every `h ∈ H` admits a decomposition `h = h₀ ^ j * k` with `j < m` and
`k ∈ K`. -/
theorem cyclic_quotient_generator {Γ : Type*} [Group Γ] [Finite Γ] {K H : Subgroup Γ}
    (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal) (hcyc : IsCyclic (H ⧸ K.subgroupOf H))
    (hHK_ne : H ≠ K) :
    ∃ (m : ℕ) (h₀ : Γ), 2 ≤ m ∧ h₀ ∈ H ∧ h₀ ∉ K ∧ h₀ ^ m ∈ K ∧
      (∀ j : ℕ, 0 < j → j < m → h₀ ^ j ∉ K) ∧
      (∀ h ∈ H, ∃ j < m, ∃ k ∈ K, h = h₀ ^ j * k) := by
  let _ := hnorm
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := H ⧸ K.subgroupOf H)
  obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective q₀
  let m : ℕ := orderOf q₀
  have hm_pos : 0 < m := orderOf_pos q₀
  have hm_ge_two : 2 ≤ m := by
    by_contra hm
    have hq1 : q₀ = 1 := orderOf_eq_one_iff.mp (by omega)
    apply hHK_ne
    refine le_antisymm (fun h hh ↦ ?_) hKH
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk ⟨h, hh⟩))
    rw [hq1, one_zpow] at hz
    exact (QuotientGroup.eq_one_iff (⟨h, hh⟩ : H)).mp hz.symm
  have hh₀_not_K : h₀.1 ∉ K := fun hK ↦ by
    have hq1 : q₀ = 1 := by
      rw [← hh₀]
      exact (QuotientGroup.eq_one_iff h₀).mpr hK
    exact absurd (orderOf_eq_one_iff.mpr hq1) (by omega)
  have hh₀_pow_m : h₀.1 ^ m ∈ K := by
    have hq : (QuotientGroup.mk (h₀ ^ m) : H ⧸ K.subgroupOf H) = 1 := by
      rw [QuotientGroup.mk_pow, hh₀, pow_orderOf_eq_one]
    exact (QuotientGroup.eq_one_iff (h₀ ^ m)).mp hq
  have hh₀_pow_lt : ∀ j : ℕ, 0 < j → j < m → h₀.1 ^ j ∉ K := fun j hj0 hjm hjK ↦ by
    have hq : q₀ ^ j = 1 := by
      rw [← hh₀, ← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff (h₀ ^ j)).mpr hjK
    exact absurd (orderOf_le_of_pow_eq_one hj0 hq) (by omega)
  refine ⟨m, h₀.1, hm_ge_two, h₀.2, hh₀_not_K, hh₀_pow_m, hh₀_pow_lt, fun h hh ↦ ?_⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk ⟨h, hh⟩))
  have hm_int_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
  let j : ℕ := (z % m).toNat
  have hmk : (QuotientGroup.mk (h₀ ^ j) : H ⧸ K.subgroupOf H) = QuotientGroup.mk ⟨h, hh⟩ := by
    rw [QuotientGroup.mk_pow, hh₀, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg z hm_int_pos.ne'), zpow_mod_orderOf, hz]
  have hmem : (h₀ ^ j)⁻¹ * ⟨h, hh⟩ ∈ K.subgroupOf H := QuotientGroup.eq.mp hmk
  refine ⟨j, ?_, (h₀.1 ^ j)⁻¹ * h, hmem, by simp⟩
  have h1 := Int.emod_nonneg z hm_int_pos.ne'
  have h2 := Int.emod_lt_of_pos z hm_int_pos
  omega

private lemma cos_sin_injOn_Ico :
    ∀ t₁ ∈ Set.Ico 0 (2 * Real.pi), ∀ t₂ ∈ Set.Ico 0 (2 * Real.pi),
      Real.cos t₁ = Real.cos t₂ → Real.sin t₁ = Real.sin t₂ → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ hcos hsin
  have hexp : Complex.exp (t₁ * Complex.I) = Complex.exp (t₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : t₁ - t₂ = k * (2 * Real.pi) := by
    have hmul : ((t₁ - t₂ : ℝ) : ℂ) * Complex.I =
        ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination sub_eq_iff_eq_add'.mpr hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
  have hpi := Real.pi_pos
  have hk_pos : (-1 : ℝ) < k := by nlinarith [ht₁.1, ht₂.2]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [ht₁.2, ht₂.1]
  have hk0 : k = 0 := by
    have hbounds : (-1 : ℤ) < k ∧ k < 1 :=
      ⟨Int.cast_lt.mp (by simpa using hk_pos), Int.cast_lt.mp (by simpa using hk_lt)⟩
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk_real
  linarith

/-- Linear isometry equivalence induced on `fixedSubspace ρ K` by an element `h` in the
normalizer of `K` when `ρ` acts by isometries on `V`. -/
noncomputable def resIsometry {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V}
    (hisom : ∀ γ : Γ, Isometry (ρ γ)) {K : Subgroup Γ} {h : Γ}
    (hh : h ∈ Subgroup.normalizer (K : Set Γ)) :
    fixedSubspace ρ K ≃ₗᵢ[ℝ] fixedSubspace ρ K where
  toFun w := ⟨ρ h w.1, rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hh w.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun w := ⟨ρ h⁻¹ w.1,
    rho_mem_fixedSubspaceSet_of_mem_normalizer ρ ((Subgroup.normalizer _).inv_mem hh) w.2⟩
  left_inv w := Subtype.ext (by
    change ρ h⁻¹ (ρ h w.1) = w.1
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
  right_inv w := Subtype.ext (by
    change ρ h (ρ h⁻¹ w.1) = w.1
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
  norm_map' w := (AddMonoidHomClass.isometry_iff_norm (ρ h)).mp (hisom h) w.1

/-- Definitional formula for `resIsometry` as a map on `fixedSubspace ρ K`. -/
theorem resIsometry_def {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) :
    ⇑(resIsometry hisom hh) = fun w ↦
      ⟨ρ h w.1, rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hh w.2⟩ := by
  rfl

/-- Underlying vector of `resIsometry hisom hh w`. -/
@[simp, grind =]
theorem resIsometry_apply {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ))
    (w : fixedSubspace ρ K) :
    (resIsometry hisom hh w : V) = ρ h w := by
  rfl

/-- Underlying vector of `(resIsometry hisom hh).symm w`. -/
@[simp, grind =]
theorem resIsometry_symm_apply {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ))
    (w : fixedSubspace ρ K) :
    ((resIsometry hisom hh).symm w : V) = ρ h⁻¹ w := by
  rfl

/-- Natural powers of `resIsometry` act on underlying vectors as `ρ (h ^ n)`. -/
theorem resIsometry_pow {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) (n : ℕ)
    (w : fixedSubspace ρ K) :
    ((resIsometry hisom hh ^ n) w : V) = ρ (h ^ n) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, resIsometry_apply, ih,
      ← mul_apply_eq_comp, ← map_mul, ← pow_succ']

/-- Integer powers of `resIsometry` act on underlying vectors as `ρ (h ^ k)`. -/
theorem resIsometry_zpow {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) (k : ℤ)
    (w : fixedSubspace ρ K) :
    ((resIsometry hisom hh ^ k) w : V) = ρ (h ^ k) w := by
  revert w
  induction k using Int.induction_on with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    rw [zpow_add_one, zpow_add_one, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      ih, resIsometry_apply, map_mul, mul_apply_eq_comp]
  | pred n ih =>
    intro w
    have hstep : (resIsometry hisom hh ^ (-(n : ℤ) - 1)) w =
        (resIsometry hisom hh).symm ((resIsometry hisom hh ^ (-(n : ℤ))) w) := by
      rw [show (-(n : ℤ) - 1 : ℤ) = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one]
      rfl
    rw [hstep, resIsometry_symm_apply, ih, ← mul_apply_eq_comp, ← map_mul, ← zpow_neg_one,
      ← zpow_add, show (-1 : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 by ring]

private lemma ker_innerSL_eq_span {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hd2 : Module.finrank ℝ W = 2) {v u : W} (hv : v ≠ 0) (hu : u ≠ 0)
    (hvu : inner ℝ v u = 0) : (ℝ ∙ u) = LinearMap.ker (innerSL ℝ v).toLinearMap := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ v).toLinearMap
  have htop : LinearMap.range (innerSL ℝ v).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨(c / ‖v‖ ^ 2) • v, ?_⟩
    change inner ℝ v ((c / ‖v‖ ^ 2) • v) = c
    rw [inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  have hker_fin : Module.finrank ℝ (LinearMap.ker (innerSL ℝ v).toLinearMap) = 1 := by
    rw [htop, finrank_top, Module.finrank_self ℝ, hd2] at hrk
    omega
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hvu)))
    (by rw [finrank_span_singleton hu, hker_fin])

/-- Pure spatial-symmetry curve construction ($H = K$, $\dim \mathrm{Fix}(K) \ge 2$): around any
regular point `x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K`, a sufficiently small Euclidean
circle in a two-dimensional plane of `fixedSubspace ρ K` yields a $C^\infty$ $2\pi$-periodic
embedded curve in the regular locus avoiding all $\Gamma \setminus H$-translates. -/
theorem exists_equivariant_periodic_curve_eq {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K H : Subgroup Γ} (hHeq : H = K)
    (hdim : 2 ≤ Module.finrank ℝ (fixedSubspace ρ K))
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K) :
    ∃ (T₀ : ℝ) (x : ℝ → V),
      0 < T₀ ∧ ContDiff ℝ (⊤ : ℕ∞) x ∧ Function.Periodic x T₀ ∧
        (∀ t : ℝ, deriv x t ≠ 0) ∧ Set.InjOn x (Set.Ico 0 T₀) ∧
        (∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K) ∧
        (∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ)) ∧
        ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let W := fixedSubspace ρ K
  have hdimW : 2 ≤ Module.finrank ℝ W := hdim
  let regW : Set W := {w | w.1 ∉ singularSet ρ K}
  let p₀ : W := ⟨x₀, hx₀.1⟩
  have hreg_sep : ∀ γ : Γ, γ ∉ K → 0 < ‖ρ γ x₀ - x₀‖ := fun γ hγ ↦ by
    by_contra hle
    exact hx₀.2 ((mem_singularSet_iff ρ K x₀).mpr
      ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, γ, hγ,
        sub_eq_zero.mp (norm_le_zero_iff.mp (not_lt.mp hle))⟩)
  let U_sep : Set W := ⋂ γ ∈ Finset.univ.filter (· ∉ K), Metric.ball p₀ (‖ρ γ x₀ - x₀‖ / 2)
  have hp₀_sep : p₀ ∈ regW ∩ U_sep := ⟨hx₀.2, Set.mem_iInter₂.mpr fun γ hγ ↦
    Metric.mem_ball_self (half_pos (hreg_sep γ (Finset.mem_filter.mp hγ).2))⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((isOpen_regW_local ρ K).inter
      (isOpen_biInter_finset fun _ _ ↦ Metric.isOpen_ball)).mem_nhds hp₀_sep
  let b := stdOrthonormalBasis ℝ W
  let i₀ : Fin (Module.finrank ℝ W) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ W) := ⟨1, by omega⟩
  let e₁ := b i₀
  let e₂ := b i₁
  let rad : ℝ := r / 2
  let xW : ℝ → W := fun t ↦ p₀ + (rad * Real.cos t) • e₁ + (rad * Real.sin t) • e₂
  let x : ℝ → V := fun t ↦ (xW t).1
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hxW_in_ball : ∀ t : ℝ, xW t ∈ Metric.ball p₀ r := fun t ↦ by
    rw [Metric.mem_ball, dist_eq_norm,
      show xW t - p₀ = (rad * Real.cos t) • e₁ + (rad * Real.sin t) • e₂ by simp [xW]; abel]
    have hnorm_sq : ‖(rad * Real.cos t) • e₁ + (rad * Real.sin t) • e₂‖ ^ 2 = rad ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero h01,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
        b.orthonormal.1 i₀, b.orthonormal.1 i₁]
      simp only [mul_one, Real.norm_eq_abs, sq_abs]
      calc (rad * Real.cos t) ^ 2 + (rad * Real.sin t) ^ 2
          = rad ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = rad ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hrad_lt : rad < r := half_lt_self hr_pos
    exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le
      (by rw [hnorm_sq]; nlinarith [show 0 < rad by positivity, hrad_lt])
  have hx_derivW : ∀ t : ℝ,
      HasDerivAt xW ((-rad * Real.sin t) • e₁ + (rad * Real.cos t) • e₂) t := fun t ↦ by
    convert (((Real.hasDerivAt_cos t).const_mul rad).smul_const e₁ |>.const_add p₀).add
      (((Real.hasDerivAt_sin t).const_mul rad).smul_const e₂) using 1
    simp [mul_neg, neg_mul]
  refine ⟨2 * Real.pi, x, by positivity [Real.pi_pos],
    (Submodule.subtypeL W).contDiff.comp
      ((contDiff_const.add ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const)).add
        ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)),
    fun t ↦ by simp [x, xW, Real.cos_add_two_pi, Real.sin_add_two_pi], fun t ↦ ?_,
    fun t₁ ht₁ t₂ ht₂ heq ↦ ?_,
    fun t ↦ ⟨(xW t).2, (hr_sub (hxW_in_ball t)).1⟩,
    fun h hh ↦ ⟨0, fun t ↦ by
      simp [(mem_fixedSubspace_iff ρ K (x t)).mp (xW t).2 h (hHeq ▸ hh)]⟩,
    fun γ hγ ↦ ?_⟩
  · change deriv (⇑(Submodule.subtypeL W) ∘ xW) t ≠ 0
    rw [((Submodule.subtypeL W).hasFDerivAt.comp_hasDerivAt t (hx_derivW t)).deriv]
    intro hzero
    have hW0 : (-rad * Real.sin t) • e₁ + (rad * Real.cos t) • e₂ = 0 := Subtype.ext hzero
    have h1 := congrArg (inner ℝ e₁) hW0
    have h2 := congrArg (inner ℝ e₂) hW0
    rw [inner_add_right, inner_smul_right, inner_smul_right, b.orthonormal.inner_eq_zero h01,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow, mul_one, mul_zero, add_zero,
      inner_zero_right] at h1
    rw [inner_add_right, inner_smul_right, inner_smul_right, b.orthonormal.inner_eq_zero h01.symm,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i₁, one_pow, mul_zero, zero_add, mul_one,
      inner_zero_right] at h2
    have h0 : rad ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) = 0 := by nlinarith
    rw [Real.cos_sq_add_sin_sq, mul_one] at h0
    nlinarith [show 0 < rad by positivity]
  · have hsub : xW t₁ = xW t₂ := Subtype.ext heq
    have hsimp : ∀ t : ℝ, inner ℝ e₁ (xW t - p₀) = rad * Real.cos t ∧
        inner ℝ e₂ (xW t - p₀) = rad * Real.sin t := fun t ↦ by
      rw [show xW t - p₀ = (rad * Real.cos t) • e₁ + (rad * Real.sin t) • e₂ by simp [xW]; abel]
      exact ⟨by
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            b.orthonormal.1 i₀, b.orthonormal.inner_eq_zero h01]
          ring,
        by
          rw [inner_add_right, inner_smul_right, inner_smul_right,
            b.orthonormal.inner_eq_zero h01.symm, real_inner_self_eq_norm_sq,
            b.orthonormal.1 i₁]
          ring⟩
    have hrad : rad ≠ 0 := by positivity
    exact cos_sin_injOn_Ico t₁ ht₁ t₂ ht₂
      (mul_left_cancel₀ hrad (by rw [← (hsimp t₁).1, ← (hsimp t₂).1, hsub]))
      (mul_left_cancel₀ hrad (by rw [← (hsimp t₁).2, ← (hsimp t₂).2, hsub]))
  · rw [Set.disjoint_left]
    rintro z ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
    have hγK : γ ∉ K := hHeq ▸ hγ
    have hball1 : xW t₁ ∈ U_sep := (hr_sub (hxW_in_ball t₁)).2
    have hball2 : xW t₂ ∈ U_sep := (hr_sub (hxW_in_ball t₂)).2
    simp only [U_sep, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      at hball1 hball2
    have d1' : ‖ρ γ (x t₁) - ρ γ x₀‖ < ‖ρ γ x₀ - x₀‖ / 2 := by
      rw [← map_sub, (AddMonoidHomClass.isometry_iff_norm (ρ γ)).mp (hisom γ)]
      simpa [x, p₀, dist_eq_norm] using hball1 γ hγK
    have d2' : ‖x t₂ - x₀‖ < ‖ρ γ x₀ - x₀‖ / 2 := by
      simpa [x, p₀, dist_eq_norm] using hball2 γ hγK
    have htri : ‖ρ γ x₀ - x₀‖ ≤ ‖ρ γ (x t₁) - ρ γ x₀‖ + ‖x t₂ - x₀‖ := by
      rw [norm_sub_rev (ρ γ (x t₁))]
      calc ‖ρ γ x₀ - x₀‖ = ‖(ρ γ x₀ - ρ γ (x t₁)) + (x t₂ - x₀)‖ := by rw [ht₂]; abel_nf
        _ ≤ ‖ρ γ x₀ - ρ γ (x t₁)‖ + ‖x t₂ - x₀‖ := norm_add_le _ _
    linarith

private lemma cw_hyperplane_elim {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : Representation ℝ Γ V}
    {K : Subgroup Γ} {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    {v_perp : fixedSubspace ρ K}
    (hker_out : ∀ w ∈ (LinearMap.ker (innerSL ℝ v_perp).toLinearMap : Set (fixedSubspace ρ K)),
      w.1 ∈ singularSet ρ K) :
    connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩ ⊆
        {w : fixedSubspace ρ K | 0 < inner ℝ v_perp w} ∨
      connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩ ⊆
        {w : fixedSubspace ρ K | inner ℝ v_perp w < 0} := by
  let W := fixedSubspace ρ K
  let regW : Set W := {w | w.1 ∉ singularSet ρ K}
  let p₀ : W := ⟨x₀, hx₀.1⟩
  let ℓ := innerSL ℝ v_perp
  let U : Set W := (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ
  have hreg_sub : regW ⊆ U := fun w hw hker ↦ hw (hker_out w hker)
  have hp₀_reg : p₀ ∈ regW := hx₀.2
  have hC_sub : connectedComponentIn regW p₀ ⊆ connectedComponentIn U p₀ :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp₀_reg)
      fun _ hw ↦ hreg_sub (connectedComponentIn_subset regW p₀ hw)
  rcases connectedComponentIn_compl_ker_eq_pos_or_neg ℓ (hreg_sub hp₀_reg) with hpos | hneg
  · exact Or.inl (hC_sub.trans (by rw [hpos]; exact Set.Subset.rfl))
  · exact Or.inr (hC_sub.trans (by rw [hneg]; exact Set.Subset.rfl))

private lemma singular_trivial_of_rotation {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K H : Subgroup Γ} (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal)
    (hd2 : Module.finrank ℝ (fixedSubspace ρ K) = 2)
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    (hH_pres_CW : ∀ (h : Γ) (_ : h ∈ H) (hh_n : h ∈ Subgroup.normalizer (K : Set Γ)),
      resIsometry hisom hh_n ⟨x₀, hx₀.1⟩ ∈
        connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩)
    {h₀ : Γ} (hh₀H : h₀ ∈ H) (hh₀_not_K : h₀ ∉ K)
    (e : ℂ ≃ₗᵢ[ℝ] fixedSubspace ρ K) (a : Circle)
    (ha : e.trans ((resIsometry hisom
      (normalizer_mem_of_normal_subgroupOf hKH hnorm hh₀H)).trans e.symm) = rotation a) :
    (a : ℂ) ≠ 1 ∧ ∀ γ : Γ, γ ∉ K → ∀ w : fixedSubspace ρ K, ρ γ w.1 = w.1 → w = 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let W := fixedSubspace ρ K
  let p₀ : W := ⟨x₀, hx₀.1⟩
  let hh₀_norm := normalizer_mem_of_normal_subgroupOf hKH hnorm hh₀H
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  let T₀ : ℂ ≃ₗᵢ[ℝ] ℂ := e.trans (res₀.trans e.symm)
  have ha_ne1 : (a : ℂ) ≠ 1 := fun ha1 ↦ by
    have h1 : T₀ (e.symm p₀) = e.symm p₀ := by
      dsimp only [T₀, res₀]
      rw [ha, rotation_apply, ha1, one_mul]
    have hfix : res₀ p₀ = p₀ := by simpa [T₀] using congrArg e h1
    exact hx₀.2 ((mem_singularSet_iff ρ K x₀).mpr ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1,
      h₀, hh₀_not_K,
      (resIsometry_apply hisom hh₀_norm p₀).symm.trans (congrArg Subtype.val hfix)⟩)
  refine ⟨ha_ne1, fun γ hγK w hw_fix ↦ ?_⟩
  by_contra hw_ne
  let w_avg : W := (Nat.card H : ℝ)⁻¹ •
    ∑ h : H, resIsometry hisom (normalizer_mem_of_normal_subgroupOf hKH hnorm h.2) p₀
  have hw_avg_fix : res₀ w_avg = w_avg := by
    dsimp only [w_avg]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨h₀, hh₀H⟩ : H)) _ _ fun h ↦ Subtype.ext ?_
    dsimp only [res₀]
    rw [resIsometry_apply, resIsometry_apply, resIsometry_apply]
    change ρ h₀ (ρ h.1 x₀) = ρ (h₀ * h.1) x₀
    rw [map_mul, mul_apply_eq_comp]
  have hw_avg_zero : w_avg = 0 := by
    have h1 : T₀ (e.symm w_avg) = e.symm w_avg := by
      change e.symm (res₀ (e (e.symm w_avg))) = e.symm w_avg
      simp [hw_avg_fix]
    dsimp only [T₀, res₀] at h1
    rw [ha, rotation_apply] at h1
    simpa using congrArg e ((mul_eq_zero.mp (by
      linear_combination h1 : ((a : ℂ) - 1) * e.symm w_avg = 0)).resolve_left
        (sub_ne_zero.mpr ha_ne1))
  have hfin_orth : Module.finrank ℝ (ℝ ∙ w)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton hw_ne, hd2] at hsum
    omega
  have hbot : (ℝ ∙ w)ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hfin_orth
    omega
  obtain ⟨v_perp, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hker_eq := ker_innerSL_eq_span hd2 hv_ne hw_ne
    (by rw [real_inner_comm]; exact hv_mem w (Submodule.mem_span_singleton_self w))
  have hker_out : ∀ z ∈ (LinearMap.ker (innerSL ℝ v_perp).toLinearMap : Set W),
      z.1 ∈ singularSet ρ K := by
    intro z hz
    rw [← hker_eq, SetLike.mem_coe, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    exact (mem_singularSet_iff ρ K _).mpr
      ⟨(mem_fixedSubspaceSet_iff ρ K _).mp (c • w).2, γ, hγK, by
        change ρ γ (c • w.1) = c • w.1
        rw [map_smul, hw_fix]⟩
  have hinner_avg : inner ℝ v_perp w_avg = 0 := by rw [hw_avg_zero, inner_zero_right]
  dsimp only [w_avg] at hinner_avg
  rw [inner_smul_right, inner_sum] at hinner_avg
  have hsum0 := (mul_eq_zero.mp hinner_avg).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos : 0 < Nat.card H).ne'))
  rcases cw_hyperplane_elim hx₀ hker_out with hpos | hneg
  · exact absurd (Finset.sum_pos (fun h _ ↦ hpos (hH_pres_CW h.1 h.2 _))
      Finset.univ_nonempty) hsum0.not_gt
  · exact absurd (Finset.sum_neg (fun h _ ↦ hneg (hH_pres_CW h.1 h.2 _))
      Finset.univ_nonempty) hsum0.not_lt

private lemma false_of_reflection {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} (hd2 : Module.finrank ℝ (fixedSubspace ρ K) = 2)
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    {h₀ : Γ} (hh₀_norm : h₀ ∈ Subgroup.normalizer (K : Set Γ)) (hh₀_not_K : h₀ ∉ K)
    (hmem_res : resIsometry hisom hh₀_norm ⟨x₀, hx₀.1⟩ ∈
      connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩)
    (e : ℂ ≃ₗᵢ[ℝ] fixedSubspace ρ K) (a : Circle)
    (ha : e.trans ((resIsometry hisom hh₀_norm).trans e.symm) =
      Complex.conjLIE.trans (rotation a)) : False := by
  let W := fixedSubspace ρ K
  let p₀ : W := ⟨x₀, hx₀.1⟩
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  let T₀ : ℂ ≃ₗᵢ[ℝ] ℂ := e.trans (res₀.trans e.symm)
  have hT₀_e : ∀ z : ℂ, e (T₀ z) = res₀ (e z) := fun z ↦ by simp [T₀]
  have hmul : (a : ℂ) * starRingEnd ℂ (a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hm_inv : ∀ w : W, res₀ (res₀ w) = w := fun w ↦ by
    have h1 : T₀ (T₀ (e.symm w)) = e.symm w := by
      dsimp only [T₀, res₀]
      rw [ha]
      simp only [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply,
        rotation_apply, map_mul, starRingEnd_self_apply]
      rw [← mul_assoc, hmul, one_mul]
    simpa [T₀] using congrArg e h1
  let w_neg : ℂ := if (a : ℂ) = 1 then Complex.I else (a : ℂ) - 1
  have hw_neg_ne : w_neg ≠ 0 := by
    dsimp only [w_neg]
    split_ifs with h1
    exacts [Complex.I_ne_zero, sub_ne_zero.mpr h1]
  have hT₀_neg : T₀ w_neg = -w_neg := by
    dsimp only [T₀, res₀]
    rw [ha, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply]
    dsimp only [w_neg]
    split_ifs with h1
    · simp [h1]
    · simp only [map_sub, map_one]
      rw [mul_sub, hmul, mul_one, neg_sub]
  let u_fix : ℂ := w_neg * Complex.I
  have hT₀_fix : T₀ u_fix = u_fix := by
    have hneg : (a : ℂ) * starRingEnd ℂ w_neg = -w_neg := by
      have h := hT₀_neg
      dsimp only [T₀, res₀] at h
      rwa [ha, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply] at h
    dsimp only [T₀, res₀]
    rw [ha, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply]
    dsimp only [u_fix]
    rw [map_mul, Complex.conj_I]
    calc (a : ℂ) * (starRingEnd ℂ w_neg * -Complex.I)
        = ((a : ℂ) * starRingEnd ℂ w_neg) * -Complex.I := by ring
      _ = w_neg * Complex.I := by rw [hneg]; ring
  have hu_inner : inner ℝ w_neg u_fix = 0 := by
    simp [Complex.inner, u_fix]
    ring
  let v_neg : W := e w_neg
  let v_fix : W := e u_fix
  have hv_neg_ne : v_neg ≠ 0 := fun h ↦ hw_neg_ne (e.map_eq_zero_iff.mp h)
  have hv_fix_ne : v_fix ≠ 0 := fun h ↦
    (mul_ne_zero hw_neg_ne Complex.I_ne_zero) (e.map_eq_zero_iff.mp h)
  have hker_eq := ker_innerSL_eq_span hd2 hv_neg_ne hv_fix_ne
    (by simpa [v_neg, v_fix] using (e.inner_map_map w_neg u_fix).trans hu_inner)
  have hker_out : ∀ w ∈ (LinearMap.ker (innerSL ℝ v_neg).toLinearMap : Set W),
      w.1 ∈ singularSet ρ K := by
    intro w hw
    rw [← hker_eq, SetLike.mem_coe, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    have hfix : res₀ (c • v_fix) = c • v_fix := by
      rw [map_smul]
      congr 1
      dsimp only [v_fix]
      rw [← hT₀_e, hT₀_fix]
    exact (mem_singularSet_iff ρ K _).mpr
      ⟨(mem_fixedSubspaceSet_iff ρ K _).mp (c • v_fix).2, h₀, hh₀_not_K,
        (resIsometry_apply hisom hh₀_norm (c • v_fix)).symm.trans (congrArg Subtype.val hfix)⟩
  have hneg_map : ∀ w : W, inner ℝ v_neg (res₀ w) = -inner ℝ v_neg w := fun w ↦ by
    calc inner ℝ v_neg (res₀ w) = inner ℝ (res₀ (res₀ v_neg)) (res₀ w) := by rw [hm_inv]
      _ = inner ℝ (res₀ v_neg) w := res₀.inner_map_map _ _
      _ = inner ℝ (-v_neg) w := by dsimp only [v_neg]; rw [← hT₀_e, hT₀_neg, map_neg]
      _ = -inner ℝ v_neg w := inner_neg_left _ _
  have hp₀_CW : p₀ ∈ connectedComponentIn {w : W | w.1 ∉ singularSet ρ K} p₀ :=
    mem_connectedComponentIn hx₀.2
  rcases cw_hyperplane_elim hx₀ hker_out with hpos | hneg
  · have h1 : 0 < inner ℝ v_neg p₀ := hpos hp₀_CW
    have h2 : 0 < inner ℝ v_neg (res₀ p₀) := hpos hmem_res
    rw [hneg_map] at h2
    linarith
  · have h1 : inner ℝ v_neg p₀ < 0 := hneg hp₀_CW
    have h2 : inner ℝ v_neg (res₀ p₀) < 0 := hneg hmem_res
    rw [hneg_map] at h2
    linarith

/-- Two-dimensional normalizer curve construction ($\dim \mathrm{Fix}(K) = 2$,
$H = N_\Gamma(K) \neq K$): if `K` is normal in `H` with cyclic quotient `H / K` and `H` fixes
setwise the regular component of `x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K`, then
`singularSet ρ K = {0}` and the unit circle in `fixedSubspace ρ K` provides a $C^\infty$
$2\pi$-periodic $H$-equivariant embedded curve avoiding all $\Gamma \setminus H$-translates. -/
theorem exists_equivariant_periodic_curve_dim_two {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K H : Subgroup Γ} (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal)
    (hcyc : IsCyclic (H ⧸ K.subgroupOf H)) (hHK_ne : H ≠ K)
    (hd2 : Module.finrank ℝ (fixedSubspace ρ K) = 2)
    (hH_norm : H = Subgroup.normalizer (K : Set Γ))
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    (hx₀H : ∀ h ∈ H, (fun y ↦ ρ h y) ''
      connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
      connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀) :
    ∃ (T₀ : ℝ) (x : ℝ → V),
      0 < T₀ ∧ ContDiff ℝ (⊤ : ℕ∞) x ∧ Function.Periodic x T₀ ∧
        (∀ t : ℝ, deriv x t ≠ 0) ∧ Set.InjOn x (Set.Ico 0 T₀) ∧
        (∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K) ∧
        (∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ)) ∧
        ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x) := by
  obtain ⟨m, h₀, hm2, hh₀H, hh₀_not_K, hh₀_pow_m, hh₀_pow_lt, hrep⟩ :=
    cyclic_quotient_generator hKH hnorm hcyc hHK_ne
  let W := fixedSubspace ρ K
  let p₀ : W := ⟨x₀, hx₀.1⟩
  let C_W : Set W := connectedComponentIn {w : W | w.1 ∉ singularSet ρ K} p₀
  have hp₀_CW : p₀ ∈ C_W := mem_connectedComponentIn hx₀.2
  have hH_pres_CW : ∀ (h : Γ) (_ : h ∈ H) (hh_n : h ∈ Subgroup.normalizer (K : Set Γ)),
      resIsometry hisom hh_n p₀ ∈ C_W := by
    intro h hh hh_n
    have hw_img : ρ h x₀ ∈ connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
      rw [← hx₀H h hh]
      refine ⟨x₀, ?_, rfl⟩
      rw [← subtypeVal_image_connectedComponentIn_regW_local hx₀]
      exact ⟨p₀, hp₀_CW, rfl⟩
    rw [← subtypeVal_image_connectedComponentIn_regW_local hx₀] at hw_img
    rcases hw_img with ⟨u, hu, hu_eq⟩
    convert hu using 1
    exact Subtype.ext (by rw [resIsometry_apply, hu_eq])
  let e : ℂ ≃ₗᵢ[ℝ] W :=
    Complex.orthonormalBasisOneI.equiv (stdOrthonormalBasis ℝ W) (finCongr hd2.symm)
  let hh₀_norm := normalizer_mem_of_normal_subgroupOf hKH hnorm hh₀H
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  let T₀ : ℂ ≃ₗᵢ[ℝ] ℂ := e.trans (res₀.trans e.symm)
  have hT₀_pow : ∀ n : ℕ, ∀ z : ℂ, (T₀ ^ n) z = e.symm ((res₀ ^ n) (e z)) := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih z]
      dsimp only [T₀]
      simp [pow_succ']
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex T₀
  · obtain ⟨_, hsing_trivial⟩ :=
      singular_trivial_of_rotation hisom hKH hnorm hd2 hx₀ hH_pres_CW hh₀H hh₀_not_K e a ha
    have hrot_pow : ∀ n : ℕ, ∀ z : ℂ, (T₀ ^ n) z = (a : ℂ) ^ n * z := fun n ↦ by
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih z,
          ha, rotation_apply, pow_succ', mul_assoc]
    have ha_pow_m : (a : ℂ) ^ m = 1 := by
      have hm_fix := hT₀_pow m 1
      have hres : (res₀ ^ m) (e 1) = e 1 := Subtype.ext <| by
        rw [resIsometry_pow]
        exact (mem_fixedSubspace_iff ρ K (e 1).1).mp (e 1).2 (h₀ ^ m) hh₀_pow_m
      rw [hres, e.symm_apply_apply, hrot_pow m 1, mul_one] at hm_fix
      exact hm_fix
    have ha_prim : IsPrimitiveRoot (a : ℂ) m := by
      refine ⟨ha_pow_m, fun l hl ↦ ?_⟩
      by_contra hndvd
      have hl_mod_pos : 0 < l % m := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd)
      have hpow_r : (a : ℂ) ^ (l % m) = 1 := by
        have h1 : (a : ℂ) ^ l = (a : ℂ) ^ (m * (l / m) + l % m) := by rw [Nat.div_add_mod]
        rw [pow_add, pow_mul, ha_pow_m, one_pow, one_mul] at h1
        exact hl ▸ h1.symm
      have hfix_r : ρ (h₀ ^ (l % m)) p₀.1 = p₀.1 := by
        rw [← resIsometry_pow hisom hh₀_norm (l % m) p₀]
        congr 1
        apply e.symm.injective
        have h1 := hT₀_pow (l % m) (e.symm p₀)
        change (T₀ ^ (l % m)) (e.symm p₀) = e.symm ((res₀ ^ (l % m)) (e (e.symm p₀))) at h1
        rw [e.apply_symm_apply, hrot_pow, hpow_r, one_mul] at h1
        exact h1.symm
      have hp0_ne : p₀ ≠ 0 := fun hp0 ↦ hx₀.2 ((mem_singularSet_iff ρ K x₀).mpr
        ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, h₀, hh₀_not_K,
          by simp [show x₀ = 0 from congrArg Subtype.val hp0]⟩)
      exact hp0_ne (hsing_trivial (h₀ ^ (l % m))
        (hh₀_pow_lt (l % m) hl_mod_pos (Nat.mod_lt l (by omega))) p₀ hfix_r)
    rw [Complex.isPrimitiveRoot_iff _ _ (by omega : m ≠ 0)] at ha_prim
    rcases ha_prim with ⟨k, _, _, hk_exp⟩
    let x : ℝ → V := fun t ↦ (e (Complex.exp (t * Complex.I))).1
    have hreg : ∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K := fun t ↦
      ⟨(e (Complex.exp (t * Complex.I))).2, fun hsing ↦ by
        rcases (mem_singularSet_iff ρ K _).mp hsing with ⟨_, g, hgK, hfix⟩
        exact Complex.exp_ne_zero _
          (e.map_eq_zero_iff.mp (hsing_trivial g hgK (e (Complex.exp (t * Complex.I))) hfix))⟩
    refine ⟨2 * Real.pi, x, by positivity [Real.pi_pos],
      ((Submodule.subtypeL W).comp e.toContinuousLinearMap).contDiff.comp
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp),
      fun t ↦ by
        dsimp only [x]
        congr 2
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
      fun t ↦ ?_, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, hreg, fun h hh ↦ ?_, fun γ hγ ↦ ?_⟩
    · have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const
          Complex.I
      have hcexp : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        simpa [mul_comm] using h1.cexp
      have hd := ((Submodule.subtypeL W).comp e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
        t hcexp
      change deriv (⇑((Submodule.subtypeL W).comp e.toContinuousLinearMap) ∘
        fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) t ≠ 0
      rw [hd.deriv]
      intro h0
      exact (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
        (e.map_eq_zero_iff.mp (Subtype.ext h0))
    · have hC : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        e.injective (Subtype.ext heq)
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hC
      have hre := congrArg Complex.re hC
      have him := congrArg Complex.im hC
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hre him
      exact cos_sin_injOn_Ico t₁ ht₁ t₂ ht₂ hre him
    · obtain ⟨j, _, k₀, hk₀K, rfl⟩ := hrep h hh
      refine ⟨2 * Real.pi * ((j * k : ℕ) : ℝ) / m, fun t ↦ ?_⟩
      have hx_fix : ρ k₀ (x t) = x t :=
        (mem_fixedSubspace_iff ρ K (x t)).mp (e (Complex.exp (t * Complex.I))).2 k₀ hk₀K
      rw [map_mul, mul_apply_eq_comp, hx_fix]
      have hpow_act : ∀ n : ℕ, ∀ z : ℂ, ρ (h₀ ^ n) (e z).1 = (e ((a : ℂ) ^ n * z)).1 := by
        intro n z
        rw [← resIsometry_pow hisom hh₀_norm n (e z)]
        congr 1
        apply e.symm.injective
        rw [← hT₀_pow n z, hrot_pow, e.symm_apply_apply]
      dsimp only [x]
      rw [hpow_act j _, ← hk_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      refine congrArg (fun z : ℂ ↦ (e (Complex.exp z)).1) ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring
    · rw [Set.disjoint_left]
      rintro z ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
      have hnorm_mem := mem_normalizer_of_rho_eq (hreg t₁) (hreg t₂) ht₂.symm
      rw [← hH_norm] at hnorm_mem
      exact hγ hnorm_mem
  · exact False.elim
      (false_of_reflection hisom hd2 hx₀ hh₀_norm hh₀_not_K (hH_pres_CW h₀ hh₀H hh₀_norm) e a ha)

end PlanarCurve

end PaperLib.Dynamics
