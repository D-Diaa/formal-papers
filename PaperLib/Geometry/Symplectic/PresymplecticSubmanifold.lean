module

public import TauCeti.Geometry.Manifold.TwoForm.Kernel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.LinearReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic

/-!
# Presymplectic Subspaces, Co-Lagrangian Submanifolds, Clean Intersections, and Sections

Linear-algebraic and manifold theory of presymplectic forms, isotropic/Lagrangian/co-Lagrangian
subspaces and submanifolds, clean intersections of Lagrangian and coisotropic submanifolds,
coisotropy rank criteria under symplectic reduction, and symplectic submanifolds via sections.
-/

@[expose] public section

open Module Manifold

/-! ### 1. Linear presymplectic subspaces -/

namespace LinearMap.BilinForm

section Semiring
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  {η : LinearMap.BilinForm R V} {W W' : Submodule R V}

/-- A submodule `W` is **isotropic** for a bilinear form `η` when `W ≤ η.orthogonal W`. -/
def IsPresymplecticIsotropic (η : LinearMap.BilinForm R V) (W : Submodule R V) : Prop :=
  W ≤ η.orthogonal W

/-- A submodule `W` is **Lagrangian** for a bilinear form `η` when `η.orthogonal W = W`. -/
def IsPresymplecticLagrangian (η : LinearMap.BilinForm R V) (W : Submodule R V) : Prop :=
  η.orthogonal W = W

/-- A submodule `W` is **co-Lagrangian** for `η` when `η.orthogonal W = W ⊕ ker η`. -/
def IsCoLagrangian (η : LinearMap.BilinForm R V) (W : Submodule R V) : Prop :=
  η.orthogonal W = W ⊔ LinearMap.ker η ∧ Disjoint W (LinearMap.ker η)

theorem isPresymplecticIsotropic_iff_le : η.IsPresymplecticIsotropic W ↔ W ≤ η.orthogonal W :=
  Iff.rfl

theorem isPresymplecticIsotropic_iff :
    η.IsPresymplecticIsotropic W ↔ ∀ x ∈ W, ∀ y ∈ W, η x y = 0 :=
  ⟨fun h x hx y hy ↦ (mem_orthogonal_iff.mp (h (x := y) hy)) x hx,
    fun h y hy ↦ mem_orthogonal_iff.mpr fun x hx ↦ h x hx y hy⟩

theorem isPresymplecticLagrangian_iff_eq :
    η.IsPresymplecticLagrangian W ↔ η.orthogonal W = W := Iff.rfl

theorem isPresymplecticLagrangian_iff :
    η.IsPresymplecticLagrangian W ↔ η.IsPresymplecticIsotropic W ∧ η.orthogonal W ≤ W := by
  rw [IsPresymplecticLagrangian, IsPresymplecticIsotropic, le_antisymm_iff, and_comm]

theorem isCoLagrangian_iff :
    η.IsCoLagrangian W ↔ η.orthogonal W = W ⊔ LinearMap.ker η ∧ Disjoint W (LinearMap.ker η) :=
  Iff.rfl

theorem IsPresymplecticIsotropic.mono (h : η.IsPresymplecticIsotropic W') (hW : W ≤ W') :
    η.IsPresymplecticIsotropic W := hW.trans (h.trans (η.orthogonal_le hW))

@[simp] theorem isPresymplecticIsotropic_bot :
    η.IsPresymplecticIsotropic (⊥ : Submodule R V) := bot_le

theorem IsPresymplecticLagrangian.isPresymplecticIsotropic
    (h : η.IsPresymplecticLagrangian W) : η.IsPresymplecticIsotropic W :=
  (isPresymplecticLagrangian_iff.mp h).1

theorem IsCoLagrangian.isPresymplecticIsotropic (h : η.IsCoLagrangian W) :
    η.IsPresymplecticIsotropic W := le_sup_left.trans h.1.symm.le

theorem IsCoLagrangian.disjoint_ker (h : η.IsCoLagrangian W) :
    Disjoint W (LinearMap.ker η) := h.2

theorem IsCoLagrangian.orthogonal_eq (h : η.IsCoLagrangian W) :
    η.orthogonal W = W ⊔ LinearMap.ker η := h.1

/-- For a reflexive bilinear form, the kernel is contained in every orthogonal complement. -/
theorem ker_le_orthogonal (hη : η.IsRefl) (W : Submodule R V) :
    LinearMap.ker η ≤ η.orthogonal W := fun _ hk ↦
  mem_orthogonal_iff.mpr fun w _ ↦ hη.eq_zero (by simpa using LinearMap.congr_fun hk w)

/-- For a reflexive bilinear form, any Lagrangian subspace contains `ker η`. -/
theorem IsPresymplecticLagrangian.ker_le (hη : η.IsRefl) (h : η.IsPresymplecticLagrangian W) :
    LinearMap.ker η ≤ W := h ▸ ker_le_orthogonal hη W

/-- For a reflexive bilinear form, an isotropic subspace satisfies `W ⊔ ker η ≤ W^η`. -/
theorem IsPresymplecticIsotropic.sup_ker_le_orthogonal (hη : η.IsRefl)
    (h : η.IsPresymplecticIsotropic W) : W ⊔ LinearMap.ker η ≤ η.orthogonal W :=
  sup_le h (ker_le_orthogonal hη W)

/-- When `ker η = ⊥`, presymplectic Lagrangian and co-Lagrangian subspaces coincide. -/
theorem isCoLagrangian_iff_isPresymplecticLagrangian_of_ker_eq_bot (hker : LinearMap.ker η = ⊥) :
    η.IsCoLagrangian W ↔ η.IsPresymplecticLagrangian W := by
  simp [IsCoLagrangian, IsPresymplecticLagrangian, hker]

/-- Transport of orthogonal complements along a linear equivalence. -/
theorem orthogonal_congr_map {V' : Type*} [AddCommMonoid V'] [Module R V'] (e : V ≃ₗ[R] V') :
    (LinearMap.BilinForm.congr e η).orthogonal (W.map e.toLinearMap) =
      (η.orthogonal W).map e.toLinearMap := by
  ext y; rw [mem_orthogonal_iff, Submodule.mem_map_equiv]
  refine ⟨fun hy x hx ↦ by simpa [congr_apply] using hy (e x) (Submodule.mem_map_of_mem hx),
    fun hy z hz ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz; simpa [congr_apply] using hy x hx

/-- Transport of kernels along a linear equivalence. -/
theorem ker_congr {V' : Type*} [AddCommMonoid V'] [Module R V'] (e : V ≃ₗ[R] V') :
    LinearMap.ker (LinearMap.BilinForm.congr e η) = (LinearMap.ker η).map e.toLinearMap := by
  ext y; rw [LinearMap.mem_ker, Submodule.mem_map_equiv, LinearMap.mem_ker]
  exact ⟨fun hy ↦ LinearMap.ext fun x ↦ by simpa [congr_apply] using LinearMap.congr_fun hy (e x),
    fun hy ↦ LinearMap.ext fun z ↦ by
      simpa [congr_apply] using LinearMap.congr_fun hy (e.symm z)⟩

theorem isPresymplecticIsotropic_congr_iff {V' : Type*} [AddCommMonoid V'] [Module R V']
    (e : V ≃ₗ[R] V') :
    (LinearMap.BilinForm.congr e η).IsPresymplecticIsotropic (W.map e.toLinearMap) ↔
      η.IsPresymplecticIsotropic W := by
  simp only [isPresymplecticIsotropic_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, congr_apply,
    LinearEquiv.symm_apply_apply]

theorem isPresymplecticLagrangian_congr_iff {V' : Type*} [AddCommMonoid V'] [Module R V']
    (e : V ≃ₗ[R] V') :
    (LinearMap.BilinForm.congr e η).IsPresymplecticLagrangian (W.map e.toLinearMap) ↔
      η.IsPresymplecticLagrangian W := by
  rw [IsPresymplecticLagrangian, IsPresymplecticLagrangian, orthogonal_congr_map,
    (Submodule.map_injective_of_injective e.injective).eq_iff]

theorem isCoLagrangian_congr_iff {V' : Type*} [AddCommMonoid V'] [Module R V'] (e : V ≃ₗ[R] V') :
    (LinearMap.BilinForm.congr e η).IsCoLagrangian (W.map e.toLinearMap) ↔ η.IsCoLagrangian W := by
  rw [IsCoLagrangian, IsCoLagrangian, orthogonal_congr_map, ker_congr, ← Submodule.map_sup,
    (Submodule.map_injective_of_injective e.injective).eq_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Submodule.disjoint_def, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun h x hx1 hx2 ↦ e.injective (by simpa using h (e x) ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩),
    fun h _ ⟨x, hx1, hxe⟩ ⟨y, hy2, hye⟩ ↦ ?_⟩
  rw [← hxe, h x hx1 (e.injective (hye.trans hxe.symm) ▸ hy2), map_zero]
end Semiring

section Ring
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {η : LinearMap.BilinForm R V} {W : Submodule R V}

/-- For an alternating form over any commutative ring, presymplectic Lagrangian subspaces are
precisely the maximal isotropic subspaces. -/
theorem isPresymplecticLagrangian_iff_maximal_isPresymplecticIsotropic (hη : η.IsAlt) :
    η.IsPresymplecticLagrangian W ↔ Maximal η.IsPresymplecticIsotropic W :=
  ⟨fun h ↦ ⟨h.isPresymplecticIsotropic, fun _ hW' hWW' ↦
      hW'.trans ((η.orthogonal_le hWW').trans h.le)⟩,
    fun h ↦ isPresymplecticLagrangian_iff.mpr ⟨h.1, fun v hv ↦
      h.2 (hη.sup_span_singleton_le_orthogonal h.1 hv) le_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))⟩⟩

/-- A co-Lagrangian subspace is maximal among isotropic subspaces disjoint from `ker η`. -/
theorem IsCoLagrangian.maximal (h : η.IsCoLagrangian W) :
    Maximal (fun U ↦ η.IsPresymplecticIsotropic U ∧ Disjoint U (LinearMap.ker η)) W := by
  refine ⟨⟨h.isPresymplecticIsotropic, h.disjoint_ker⟩, fun W' ⟨hW'iso, hW'disj⟩ hWW' x hx ↦ ?_⟩
  obtain ⟨w, hw, k, hk, rfl⟩ := Submodule.mem_sup.mp (h.1 ▸ η.orthogonal_le hWW' (hW'iso hx))
  have hkW' : k ∈ W' := (show k = (w + k) - w by abel) ▸ W'.sub_mem hx (hWW' hw)
  simpa [Submodule.disjoint_def.mp hW'disj k hkW' hk] using hw
end Ring

section Field
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {η : LinearMap.BilinForm K V} {W : Submodule K V}

/-- Over a field, co-Lagrangian subspaces of an alternating bilinear form are precisely the
maximal isotropic subspaces disjoint from the kernel, in arbitrary dimension. -/
theorem isCoLagrangian_iff_maximal (hη : η.IsAlt) :
    η.IsCoLagrangian W ↔
      Maximal (fun U ↦ η.IsPresymplecticIsotropic U ∧ Disjoint U (LinearMap.ker η)) W := by
  refine ⟨IsCoLagrangian.maximal, fun h ↦ ⟨le_antisymm ?_
    (h.1.1.sup_ker_le_orthogonal hη.isRefl), h.1.2⟩⟩
  intro v hv
  let W' : Submodule K V := W ⊔ K ∙ v
  have hW'iso : η.IsPresymplecticIsotropic W' := hη.sup_span_singleton_le_orthogonal h.1.1 hv
  by_cases hdisj : Disjoint W' (LinearMap.ker η)
  · exact Submodule.mem_sup_left (h.2 ⟨hW'iso, hdisj⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  · rw [Submodule.disjoint_def] at hdisj; push Not at hdisj
    obtain ⟨x, hxW', hxker, hx0⟩ := hdisj
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hxW'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hc : c ≠ 0 := by
      rintro rfl; simp only [zero_smul, add_zero] at hxker hx0
      exact hx0 (Submodule.disjoint_def.mp h.1.2 w hw hxker)
    have hv_eq : v = (-c⁻¹) • w + c⁻¹ • (w + c • v) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, neg_add_cancel_left]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (W.smul_mem _ hw))
      (Submodule.mem_sup_right ((LinearMap.ker η).smul_mem _ hxker))

section FiniteDimensional
variable [FiniteDimensional K V]

/-- For an isotropic subspace, `2 * dim W ≤ dim V + dim (W ∩ ker η)`. -/
theorem IsPresymplecticIsotropic.two_mul_finrank_le_add_inf (h : η.IsPresymplecticIsotropic W) :
    2 * finrank K W ≤ finrank K V + finrank K ↥(W ⊓ LinearMap.ker η) := by
  have := η.finrank_add_finrank_orthogonal' W; have := Submodule.finrank_mono h; omega

/-- For an isotropic subspace, `2 * dim W ≤ dim V + dim ker η`. -/
theorem IsPresymplecticIsotropic.two_mul_finrank_le (h : η.IsPresymplecticIsotropic W) :
    2 * finrank K W ≤ finrank K V + finrank K (LinearMap.ker η) := by
  have := h.two_mul_finrank_le_add_inf
  have : finrank K ↥(W ⊓ LinearMap.ker η) ≤ finrank K (LinearMap.ker η) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- For a subspace disjoint from `ker η`, `dim W + dim W^η = dim V`. -/
theorem finrank_add_finrank_orthogonal_of_disjoint_ker (hdisj : Disjoint W (LinearMap.ker η)) :
    finrank K W + finrank K (η.orthogonal W) = finrank K V := by
  have h := η.finrank_add_finrank_orthogonal' W
  rwa [hdisj.eq_bot, finrank_bot, add_zero] at h

/-- For an isotropic subspace disjoint from `ker η` of a reflexive form,
`2 * dim W + dim ker η ≤ dim V`. -/
theorem IsPresymplecticIsotropic.two_mul_finrank_add_le_of_disjoint_ker (hη : η.IsRefl)
    (h : η.IsPresymplecticIsotropic W) (hdisj : Disjoint W (LinearMap.ker η)) :
    2 * finrank K W + finrank K (LinearMap.ker η) ≤ finrank K V := by
  have := finrank_add_finrank_orthogonal_of_disjoint_ker hdisj
  have : finrank K ↥(W ⊔ LinearMap.ker η) ≤ finrank K (η.orthogonal W) :=
    Submodule.finrank_mono (h.sup_ker_le_orthogonal hη)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker η)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h3; omega

/-- Dimension characterization of presymplectic Lagrangian subspaces in finite dimension:
`W` is Lagrangian iff `W` is isotropic and `2 * dim W = dim V + dim ker η`. -/
theorem isPresymplecticLagrangian_iff_finrank (hη : η.IsRefl) :
    η.IsPresymplecticLagrangian W ↔
      η.IsPresymplecticIsotropic W ∧
        2 * finrank K W = finrank K V + finrank K (LinearMap.ker η) := by
  refine ⟨fun h ↦ ?_, fun ⟨hiso, hdim⟩ ↦ ?_⟩
  · have h1 := η.finrank_add_finrank_orthogonal' W
    rw [h, inf_eq_right.mpr (h.ker_le hη)] at h1
    exact ⟨h.isPresymplecticIsotropic, by omega⟩
  · have := η.finrank_add_finrank_orthogonal' W
    have : finrank K ↥(W ⊓ LinearMap.ker η) ≤ finrank K (LinearMap.ker η) :=
      Submodule.finrank_mono inf_le_right
    have : finrank K W ≤ finrank K (η.orthogonal W) := Submodule.finrank_mono hiso
    exact (Submodule.eq_of_le_of_finrank_eq hiso (by omega)).symm

/-- Dimension characterization of co-Lagrangian subspaces in finite dimension:
`W` is co-Lagrangian iff `W` is isotropic, disjoint from `ker η`, and
`2 * dim W + dim ker η = dim V`. -/
theorem isCoLagrangian_iff_finrank (hη : η.IsRefl) :
    η.IsCoLagrangian W ↔
      η.IsPresymplecticIsotropic W ∧ Disjoint W (LinearMap.ker η) ∧
        2 * finrank K W + finrank K (LinearMap.ker η) = finrank K V := by
  refine ⟨fun h ↦ ?_, fun ⟨hiso, hdisj, hdim⟩ ↦ ?_⟩
  · have := finrank_add_finrank_orthogonal_of_disjoint_ker h.disjoint_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker η)
    rw [h.disjoint_ker.eq_bot, finrank_bot, add_zero, ← h.orthogonal_eq] at h2
    exact ⟨h.isPresymplecticIsotropic, h.disjoint_ker, by omega⟩
  · refine ⟨(Submodule.eq_of_le_of_finrank_eq (hiso.sup_ker_le_orthogonal hη) ?_).symm, hdisj⟩
    have := finrank_add_finrank_orthogonal_of_disjoint_ker hdisj
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker η)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h2; omega

private theorem exists_maximal_submodule_of_nonempty {P : Submodule K V → Prop}
    (hne : ∃ W, P W) : ∃ W, Maximal P W := by
  classical
  let s : Finset ℕ := (Finset.range (finrank K V + 1)).filter fun d ↦
    ∃ W : Submodule K V, P W ∧ finrank K W = d
  obtain ⟨W₀, hW₀⟩ := hne
  have hs : s.Nonempty := ⟨finrank K W₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W₀)), W₀, hW₀, rfl⟩⟩
  obtain ⟨d, hd, hmax⟩ := s.exists_max_image (fun n : ℕ ↦ n) hs
  obtain ⟨W, hPW, hdimW⟩ := (Finset.mem_filter.mp hd).2
  refine ⟨W, hPW, fun W' hPW' hWW' ↦ ?_⟩
  have hmem' : finrank K W' ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W')), W', hPW', rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hWW' (hdimW ▸ hmax _ hmem')).ge

/-- Every finite-dimensional alternating bilinear space admits a presymplectic Lagrangian
subspace. -/
theorem IsAlt.exists_isPresymplecticLagrangian (hη : η.IsAlt) :
    ∃ W : Submodule K V, η.IsPresymplecticLagrangian W := by
  obtain ⟨W, hW⟩ := exists_maximal_submodule_of_nonempty (K := K) (V := V)
    (P := η.IsPresymplecticIsotropic) ⟨⊥, isPresymplecticIsotropic_bot⟩
  exact ⟨W, (isPresymplecticLagrangian_iff_maximal_isPresymplecticIsotropic hη).mpr hW⟩

/-- Every finite-dimensional alternating bilinear space admits a co-Lagrangian subspace. -/
theorem IsAlt.exists_isCoLagrangian (hη : η.IsAlt) :
    ∃ W : Submodule K V, η.IsCoLagrangian W := by
  obtain ⟨W, hW⟩ := exists_maximal_submodule_of_nonempty (K := K) (V := V)
    (P := fun U ↦ η.IsPresymplecticIsotropic U ∧ Disjoint U (LinearMap.ker η))
    ⟨⊥, isPresymplecticIsotropic_bot, disjoint_bot_left⟩
  exact ⟨W, (isCoLagrangian_iff_maximal hη).mpr hW⟩

/-- In finite dimension, Lagrangian and co-Lagrangian subspaces coincide for an alternating form
iff `ker η = ⊥`. -/
theorem IsAlt.forall_isPresymplecticLagrangian_iff_isCoLagrangian_iff (hη : η.IsAlt) :
    (∀ W : Submodule K V, η.IsPresymplecticLagrangian W ↔ η.IsCoLagrangian W) ↔
      LinearMap.ker η = ⊥ := by
  refine ⟨fun h ↦ ?_,
    fun hker W ↦ (isCoLagrangian_iff_isPresymplecticLagrangian_of_ker_eq_bot hker).symm⟩
  obtain ⟨W, hW⟩ := hη.exists_isPresymplecticLagrangian
  exact (Submodule.eq_bot_iff _).mpr fun k hk ↦
    Submodule.disjoint_def.mp ((h W).mp hW).disjoint_ker k (hW.ker_le hη.isRefl hk) hk
end FiniteDimensional
end Field

section QuotientReduction
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {η : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}

/-- The symplectic orthogonal in `V ⧸ ker η` of the quotient image of `W` is the quotient image
of `W^η`. -/
theorem IsAlt.orthogonal_map_mkQ (hη : η.IsAlt) (W : Submodule ℝ V) :
    hη.symplecticFormQuotKer.orthogonal (W.map (LinearMap.ker η).mkQ) =
      (η.orthogonal W).map (LinearMap.ker η).mkQ := by
  ext y
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    rw [TauCeti.SymplecticForm.mem_orthogonal_iff, Submodule.mem_map]
    refine ⟨fun hv ↦ ⟨v, mem_orthogonal_iff.mpr fun w hw ↦ by
      simpa using hv (Submodule.Quotient.mk w) (Submodule.mem_map_of_mem hw), rfl⟩, ?_⟩
    rintro ⟨u, hu, huv⟩ z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    rw [Submodule.mkQ_apply] at huv ⊢
    have hdiff : u - v ∈ LinearMap.ker η := (Submodule.Quotient.eq _).mp huv
    have h0 : η w (u - v) = 0 :=
      hη.isRefl.eq_zero (by simpa using LinearMap.congr_fun hdiff w)
    have hwu : η w u = 0 := mem_orthogonal_iff.mp hu w hw
    have hsub : η w (u - v) = η w u - η w v := map_sub (η w) u v
    change hη.symplecticFormQuotKer (Submodule.Quotient.mk w) (Submodule.Quotient.mk v) = 0
    rw [symplecticFormQuotKer_mk]; linarith

/-- Pullback along `mkQ` of the quotient symplectic orthogonal recovers `W^η`. -/
theorem IsAlt.comap_mkQ_orthogonal_map_mkQ (hη : η.IsAlt) (W : Submodule ℝ V) :
    (hη.symplecticFormQuotKer.orthogonal (W.map (LinearMap.ker η).mkQ)).comap
        (LinearMap.ker η).mkQ =
      η.orthogonal W := by
  rw [hη.orthogonal_map_mkQ, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_eq_left.mpr (ker_le_orthogonal hη.isRefl W)]

/-- `W` is isotropic for `η` iff its image in `V ⧸ ker η` is isotropic for the reduced form. -/
theorem IsAlt.isPresymplecticIsotropic_iff_map_mkQ (hη : η.IsAlt) :
    η.IsPresymplecticIsotropic W ↔
      hη.symplecticFormQuotKer.IsIsotropic (W.map (LinearMap.ker η).mkQ) := by
  rw [IsPresymplecticIsotropic, TauCeti.SymplecticForm.isIsotropic_iff_le,
    Submodule.map_le_iff_le_comap, hη.comap_mkQ_orthogonal_map_mkQ]

private theorem symplectic_isLagrangian_iff_eq {U : Type*} [AddCommGroup U] [Module ℝ U]
    {σ : TauCeti.SymplecticForm U} {L : Submodule ℝ U} :
    σ.IsLagrangian L ↔ σ.orthogonal L = L := by
  rw [TauCeti.SymplecticForm.isLagrangian_iff, TauCeti.SymplecticForm.isIsotropic_iff_le,
    TauCeti.SymplecticForm.isCoisotropic_iff_le, le_antisymm_iff, and_comm]

/-- `W` is Lagrangian for `η` iff `ker η ≤ W` and its quotient image is Lagrangian. -/
theorem IsAlt.isPresymplecticLagrangian_iff_map_mkQ (hη : η.IsAlt) :
    η.IsPresymplecticLagrangian W ↔
      LinearMap.ker η ≤ W ∧
        hη.symplecticFormQuotKer.IsLagrangian (W.map (LinearMap.ker η).mkQ) := by
  rw [symplectic_isLagrangian_iff_eq]
  refine ⟨fun h ↦ ⟨h.ker_le hη.isRefl, by rw [hη.orthogonal_map_mkQ, h]⟩, fun ⟨hker, hlag⟩ ↦ ?_⟩
  have hcomap := congrArg (Submodule.comap (LinearMap.ker η).mkQ) hlag
  rwa [hη.comap_mkQ_orthogonal_map_mkQ, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_eq_left.mpr hker] at hcomap

/-- `W` is co-Lagrangian for `η` iff `Disjoint W (ker η)` and its quotient image is Lagrangian. -/
theorem IsAlt.isCoLagrangian_iff_map_mkQ (hη : η.IsAlt) :
    η.IsCoLagrangian W ↔
      Disjoint W (LinearMap.ker η) ∧
        hη.symplecticFormQuotKer.IsLagrangian (W.map (LinearMap.ker η).mkQ) := by
  rw [symplectic_isLagrangian_iff_eq]
  refine ⟨fun h ↦ ⟨h.disjoint_ker, ?_⟩, fun ⟨hdisj, hlag⟩ ↦ ?_⟩
  · have hbot : (LinearMap.ker η).map (LinearMap.ker η).mkQ = ⊥ :=
      le_bot_iff.mp <| Submodule.map_le_iff_le_comap.mpr
        (by rw [Submodule.comap_bot, Submodule.ker_mkQ])
    rw [hη.orthogonal_map_mkQ, h.orthogonal_eq, Submodule.map_sup, hbot, sup_bot_eq]
  · have hcomap := congrArg (Submodule.comap (LinearMap.ker η).mkQ) hlag
    rw [hη.comap_mkQ_orthogonal_map_mkQ, Submodule.comap_map_eq, Submodule.ker_mkQ] at hcomap
    exact ⟨hcomap, hdisj⟩

/-- In finite dimension over `ℝ`, the rank `dim V - dim ker η` of an alternating form is even. -/
theorem IsAlt.even_finrank_sub_ker [FiniteDimensional ℝ V] (hη : η.IsAlt) :
    Even (finrank ℝ V - finrank ℝ (LinearMap.ker η)) := by
  have := Submodule.finrank_quotient_add_finrank (LinearMap.ker η)
  have heven := hη.symplecticFormQuotKer.even_finrank
  have hsub : finrank ℝ V - finrank ℝ (LinearMap.ker η) = finrank ℝ (V ⧸ LinearMap.ker η) := by
    omega
  rwa [hsub]
end QuotientReduction

end LinearMap.BilinForm

/-! ### 2. Linear coisotropy rank criterion and clean intersection -/

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : SymplecticForm V} {U L : Submodule ℝ V}

@[simp] theorem toBilinForm_isPresymplecticIsotropic_iff (σ : SymplecticForm V)
    (U : Submodule ℝ V) : σ.toBilinForm.IsPresymplecticIsotropic U ↔ σ.IsIsotropic U := by
  rw [LinearMap.BilinForm.isPresymplecticIsotropic_iff_le, isIsotropic_iff_le, orthogonal_def]

@[simp] theorem toBilinForm_isPresymplecticLagrangian_iff (σ : SymplecticForm V)
    (U : Submodule ℝ V) : σ.toBilinForm.IsPresymplecticLagrangian U ↔ σ.IsLagrangian U := by
  rw [LinearMap.BilinForm.IsPresymplecticLagrangian, isLagrangian_iff, isIsotropic_iff_le,
    isCoisotropic_iff_le, le_antisymm_iff, and_comm, orthogonal_def]

@[simp] theorem toBilinForm_isCoLagrangian_iff (σ : SymplecticForm V) (U : Submodule ℝ V) :
    σ.toBilinForm.IsCoLagrangian U ↔ σ.IsLagrangian U := by
  rw [LinearMap.BilinForm.isCoLagrangian_iff_isPresymplecticLagrangian_of_ker_eq_bot
    σ.nondegenerate.ker_eq_bot, toBilinForm_isPresymplecticLagrangian_iff]

section FiniteDimensional
variable [FiniteDimensional ℝ V]

/-- **Linear coisotropy rank criterion.** A subspace `U` of a finite-dimensional symplectic space
is coisotropic iff `dim ker (σ|_U) + dim U = dim V`. -/
theorem isCoisotropic_iff_finrank_ker_restrict_add :
    σ.IsCoisotropic U ↔
      finrank ℝ (LinearMap.ker (σ.toBilinForm.restrict U)) + finrank ℝ U = finrank ℝ V := by
  have hmap : finrank ℝ (LinearMap.ker (σ.toBilinForm.restrict U)) =
      finrank ℝ ↥(U ⊓ σ.orthogonal U) := by
    rw [← σ.map_subtype_ker_restrict U, Submodule.finrank_map_subtype_eq]
  have := σ.finrank_add_finrank_orthogonal U; rw [hmap]
  refine ⟨fun h ↦ by rw [inf_eq_right.mpr (isCoisotropic_iff_le.mp h)]; omega, fun h ↦ ?_⟩
  have heq : U ⊓ σ.orthogonal U = σ.orthogonal U :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact isCoisotropic_iff_le.mpr (heq ▸ inf_le_left)

/-- **Coisotropy rank criterion for injective pullbacks.** An injective linear map `ι : W → V`
pulling `σ` back to `B` has coisotropic image iff `dim ker B + dim W = dim V`. -/
theorem isCoisotropic_range_iff_finrank_ker_add {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {ι : W →ₗ[ℝ] V} (hι : Function.Injective ι)
    (hσ : ∀ w w', σ (ι w) (ι w') = B w w') :
    σ.IsCoisotropic (LinearMap.range ι) ↔
      finrank ℝ (LinearMap.ker B) + finrank ℝ W = finrank ℝ V := by
  refine ⟨fun hC ↦ σ.finrank_ker_add_finrank_of_isCoisotropic hι hσ hC, fun hdim ↦ ?_⟩
  have : FiniteDimensional ℝ W := .of_injective ι hι
  have hmap : (LinearMap.ker B).map ι = LinearMap.range ι ⊓ σ.orthogonal (LinearMap.range ι) := by
    rw [σ.ker_eq_comap_orthogonal_range hσ, Submodule.map_comap_eq]
  have hker : finrank ℝ (LinearMap.ker B) =
      finrank ℝ ↥(LinearMap.range ι ⊓ σ.orthogonal (LinearMap.range ι)) := by
    rw [← hmap, (Submodule.equivMapOfInjective ι hι _).finrank_eq]
  have := LinearMap.finrank_range_of_inj hι
  have := σ.finrank_add_finrank_orthogonal (LinearMap.range ι)
  have heq : LinearMap.range ι ⊓ σ.orthogonal (LinearMap.range ι) =
      σ.orthogonal (LinearMap.range ι) :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact isCoisotropic_iff_le.mpr (heq ▸ inf_le_left)

/-- **Linear clean intersection identity.** For an injective `ι : U → V` pulling `σ` back to `η`
with coisotropic range and a Lagrangian `L ≤ V`, `(ι⁻¹ L)^η = ι⁻¹ L ⊔ ker η`. -/
theorem orthogonal_comap_eq_sup_ker_of_isLagrangian_of_isCoisotropic
    {U : Type*} [AddCommGroup U] [Module ℝ U] {η : LinearMap.BilinForm ℝ U} {ι : U →ₗ[ℝ] V}
    (hι : Function.Injective ι) (hσ : ∀ u u', σ (ι u) (ι u') = η u u')
    (hC : σ.IsCoisotropic (LinearMap.range ι)) (hL : σ.IsLagrangian L) :
    η.orthogonal (L.comap ι) = L.comap ι ⊔ LinearMap.ker η := by
  apply Submodule.map_injective_of_injective hι
  have hmap_orth : (η.orthogonal (L.comap ι)).map ι =
      LinearMap.range ι ⊓ σ.orthogonal (LinearMap.range ι ⊓ L) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf,
      LinearMap.mem_range, mem_orthogonal_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, rfl⟩, fun w ⟨⟨u', hu'⟩, hu'L⟩ ↦ ?_⟩
      subst hu'; exact (hσ u' u).trans (hu u' hu'L)
    · rintro ⟨⟨u, rfl⟩, hv⟩
      exact ⟨u, fun u' hu' ↦ (hσ u' u).symm.trans (hv (ι u') ⟨⟨u', rfl⟩, hu'⟩), rfl⟩
  have hLeq : σ.orthogonal L = L := (toBilinForm_isPresymplecticLagrangian_iff σ L).mpr hL
  rw [hmap_orth, Submodule.map_sup, Submodule.map_comap_eq, σ.map_ker_eq_orthogonal_range hσ hC,
    σ.orthogonal_inf, hLeq]
  have hmod := sup_inf_assoc_of_le L (isCoisotropic_iff_le.mp hC)
  rw [inf_comm (LinearMap.range ι) (σ.orthogonal (LinearMap.range ι) ⊔ L), hmod,
    sup_comm (σ.orthogonal (LinearMap.range ι)), inf_comm L (LinearMap.range ι)]

/-- For an injective pullback `ι : U → V` with coisotropic image and a Lagrangian `L ≤ V`,
`ι⁻¹(L)` is co-Lagrangian for `η = ι^* σ` iff it is disjoint from `ker η`. -/
theorem isCoLagrangian_comap_iff_disjoint_ker
    {U : Type*} [AddCommGroup U] [Module ℝ U] {η : LinearMap.BilinForm ℝ U} {ι : U →ₗ[ℝ] V}
    (hι : Function.Injective ι) (hσ : ∀ u u', σ (ι u) (ι u') = η u u')
    (hC : σ.IsCoisotropic (LinearMap.range ι)) (hL : σ.IsLagrangian L) :
    η.IsCoLagrangian (L.comap ι) ↔ Disjoint (L.comap ι) (LinearMap.ker η) :=
  ⟨LinearMap.BilinForm.IsCoLagrangian.disjoint_ker, fun hdisj ↦
    ⟨σ.orthogonal_comap_eq_sup_ker_of_isLagrangian_of_isCoisotropic hι hσ hC hL, hdisj⟩⟩

/-- Specialization of the linear clean intersection identity to a coisotropic subspace `U ≤ V`. -/
theorem orthogonal_comap_restrict_eq_sup_ker (hU : σ.IsCoisotropic U) (hL : σ.IsLagrangian L) :
    (σ.toBilinForm.restrict U).orthogonal (L.comap U.subtype) =
      L.comap U.subtype ⊔ LinearMap.ker (σ.toBilinForm.restrict U) :=
  σ.orthogonal_comap_eq_sup_ker_of_isLagrangian_of_isCoisotropic U.injective_subtype
    (fun _ _ ↦ rfl) (by simpa [Submodule.range_subtype] using hU) hL
end FiniteDimensional

end TauCeti.SymplecticForm

/-! ### 3. Manifold presymplectic forms, submanifolds, clean intersections, and sections -/

namespace TauCeti.SmoothTwoForm

open scoped ContDiff Manifold

section Basic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {η : SmoothTwoForm I M} {k : ℕ}

/-- A smooth two-form `η` on `M` is **presymplectic of kernel rank `k`** when it is closed and
`dim ker η_x = k` for every `x ∈ M`. -/
structure IsPresymplectic (η : SmoothTwoForm I M) (k : ℕ) : Prop where
  /-- A presymplectic form is closed. -/
  isClosed : η.IsClosed
  /-- The pointwise kernel has constant dimension `k`. -/
  finrank_ker : ∀ x : M, finrank ℝ (LinearMap.ker (η.bilinFormAt x)) = k

theorem isPresymplectic_iff :
    η.IsPresymplectic k ↔
      η.IsClosed ∧ ∀ x : M, finrank ℝ (LinearMap.ker (η.bilinFormAt x)) = k :=
  ⟨fun h ↦ ⟨h.isClosed, h.finrank_ker⟩, fun ⟨hc, hk⟩ ↦ ⟨hc, hk⟩⟩

/-- Every symplectic form is presymplectic of kernel rank `0`. -/
theorem IsSymplectic.isPresymplectic_zero (h : η.IsSymplectic) : η.IsPresymplectic 0 :=
  ⟨h.isClosed, fun x ↦ by
    rw [(h.isNondegenerate.nondegenerate_bilinFormAt x).ker_eq_bot, finrank_bot]⟩

/-- On a finite-dimensional manifold, presymplectic of kernel rank `0` equals symplectic. -/
theorem isPresymplectic_zero_iff_isSymplectic [FiniteDimensional ℝ E] :
    η.IsPresymplectic 0 ↔ η.IsSymplectic :=
  ⟨fun h ↦ ⟨h.isClosed, isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.mpr fun x ↦
      Submodule.finrank_eq_zero.mp (h.finrank_ker x)⟩,
    IsSymplectic.isPresymplectic_zero⟩

/-- The characteristic foliation of a presymplectic two-form of kernel rank `k`. -/
noncomputable def IsPresymplectic.characteristicFoliation [FiniteDimensional ℝ E]
    (h : η.IsPresymplectic k) {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I (n + 1) M]
    (hn : 1 ≤ n) : Foliation I n M k :=
  η.characteristicFoliation h.isClosed h.finrank_ker hn

@[simp] theorem IsPresymplectic.characteristicFoliation_distribution [FiniteDimensional ℝ E]
    (h : η.IsPresymplectic k) {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I (n + 1) M]
    (hn : 1 ≤ n) (x : M) :
    (h.characteristicFoliation hn).distribution x = LinearMap.ker (η.bilinFormAt x) :=
  SmoothForm.characteristicFoliation_distribution _ _ _ hn x
end Basic

section SubmanifoldPredicates
variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {η : SmoothTwoForm I M} {f : N → M}

/-- A map `f : N → M` is **isotropic** for `η` when every tangent image `df_x(T_x N)` is
isotropic for `η_(f x)`. -/
def IsPresymplecticIsotropicMap (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H')
    (f : N → M) : Prop :=
  ∀ x, (η.bilinFormAt (f x)).IsPresymplecticIsotropic
    (LinearMap.range (mfderiv J I f x).toLinearMap)

/-- A map `f : N → M` is **presymplectic Lagrangian** for `η` when every tangent image equals
its `η_(f x)`-orthogonal complement. -/
def IsPresymplecticLagrangianMap (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H')
    (f : N → M) : Prop :=
  ∀ x, (η.bilinFormAt (f x)).IsPresymplecticLagrangian
    (LinearMap.range (mfderiv J I f x).toLinearMap)

/-- A map `f : N → M` is **co-Lagrangian** for `η` when every tangent image is co-Lagrangian for
`η_(f x)`. -/
def IsCoLagrangianMap (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H') (f : N → M) : Prop :=
  ∀ x, (η.bilinFormAt (f x)).IsCoLagrangian (LinearMap.range (mfderiv J I f x).toLinearMap)

/-- A smooth embedding whose tangent images are isotropic for `η`. -/
structure IsPresymplecticIsotropicEmbedding (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H')
    (f : N → M) : Prop where
  /-- The parametrization is a smooth immersion. -/
  isImmersion : Manifold.IsImmersion J I ∞ f
  /-- The parametrization is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- Every tangent image is isotropic for `η`. -/
  isPresymplecticIsotropicMap : η.IsPresymplecticIsotropicMap J f

/-- A smooth embedding whose tangent images are presymplectic Lagrangian for `η`. -/
structure IsPresymplecticLagrangianEmbedding (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H')
    (f : N → M) : Prop where
  /-- The parametrization is a smooth immersion. -/
  isImmersion : Manifold.IsImmersion J I ∞ f
  /-- The parametrization is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- Every tangent image is presymplectic Lagrangian for `η`. -/
  isPresymplecticLagrangianMap : η.IsPresymplecticLagrangianMap J f

/-- A smooth embedding whose tangent images are co-Lagrangian for `η`. -/
structure IsCoLagrangianEmbedding (η : SmoothTwoForm I M) (J : ModelWithCorners ℝ F H')
    (f : N → M) : Prop where
  /-- The parametrization is a smooth immersion. -/
  isImmersion : Manifold.IsImmersion J I ∞ f
  /-- The parametrization is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- Every tangent image is co-Lagrangian for `η`. -/
  isCoLagrangianMap : η.IsCoLagrangianMap J f

theorem isPresymplecticIsotropicMap_iff :
    η.IsPresymplecticIsotropicMap J f ↔
      ∀ x (v w : TangentSpace J x),
        SmoothBundleForm.eval₂ η (f x) (mfderiv J I f x v) (mfderiv J I f x w) = 0 :=
  forall_congr' fun _ ↦ by
    simp only [LinearMap.BilinForm.isPresymplecticIsotropic_iff, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, SmoothForm.bilinFormAt_apply,
      ContinuousLinearMap.coe_coe]

/-- A smooth map is presymplectic isotropic if and only if it pulls `η` back to zero. -/
theorem isPresymplecticIsotropicMap_iff_mpullback_eq_zero [IsManifold J ∞ N]
    (hf : ContMDiff J I ∞ f) :
    η.IsPresymplecticIsotropicMap J f ↔ SmoothForm.mpullback f hf η = 0 := by
  rw [isPresymplecticIsotropicMap_iff, SmoothBundleForm.ext_eval₂_iff]
  simp only [SmoothForm.eval₂_mpullback]; simp

theorem IsPresymplecticLagrangianMap.isPresymplecticIsotropicMap
    (h : η.IsPresymplecticLagrangianMap J f) : η.IsPresymplecticIsotropicMap J f :=
  fun x ↦ (h x).isPresymplecticIsotropic

theorem IsCoLagrangianMap.isPresymplecticIsotropicMap (h : η.IsCoLagrangianMap J f) :
    η.IsPresymplecticIsotropicMap J f := fun x ↦ (h x).isPresymplecticIsotropic

theorem IsCoLagrangianMap.disjoint_ker (h : η.IsCoLagrangianMap J f) (x : N) :
    Disjoint (LinearMap.range (mfderiv J I f x).toLinearMap)
      (LinearMap.ker (η.bilinFormAt (f x))) := (h x).disjoint_ker

theorem IsPresymplecticIsotropicEmbedding.isSmoothEmbedding
    (h : η.IsPresymplecticIsotropicEmbedding J f) : Manifold.IsSmoothEmbedding J I ∞ f :=
  ⟨h.isImmersion, h.isEmbedding⟩

theorem IsPresymplecticLagrangianEmbedding.isSmoothEmbedding
    (h : η.IsPresymplecticLagrangianEmbedding J f) : Manifold.IsSmoothEmbedding J I ∞ f :=
  ⟨h.isImmersion, h.isEmbedding⟩

theorem IsCoLagrangianEmbedding.isSmoothEmbedding
    (h : η.IsCoLagrangianEmbedding J f) : Manifold.IsSmoothEmbedding J I ∞ f :=
  ⟨h.isImmersion, h.isEmbedding⟩

@[simp] theorem isPresymplecticIsotropicEmbedding_iff_of_isSmoothEmbedding
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) :
    η.IsPresymplecticIsotropicEmbedding J f ↔ η.IsPresymplecticIsotropicMap J f :=
  ⟨fun h ↦ h.isPresymplecticIsotropicMap, fun h ↦ ⟨hf.isImmersion, hf.isEmbedding, h⟩⟩

@[simp] theorem isPresymplecticLagrangianEmbedding_iff_of_isSmoothEmbedding
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) :
    η.IsPresymplecticLagrangianEmbedding J f ↔ η.IsPresymplecticLagrangianMap J f :=
  ⟨fun h ↦ h.isPresymplecticLagrangianMap, fun h ↦ ⟨hf.isImmersion, hf.isEmbedding, h⟩⟩

@[simp] theorem isCoLagrangianEmbedding_iff_of_isSmoothEmbedding
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) :
    η.IsCoLagrangianEmbedding J f ↔ η.IsCoLagrangianMap J f :=
  ⟨fun h ↦ h.isCoLagrangianMap, fun h ↦ ⟨hf.isImmersion, hf.isEmbedding, h⟩⟩

private theorem bilinFormAt_eq_symplecticFormAt_toBilinForm (hη : η.IsNondegenerate) (x : M) :
    η.bilinFormAt x = (hη.symplecticFormAt x).toBilinForm :=
  LinearMap.ext₂ fun _ _ ↦ by rw [SmoothForm.bilinFormAt_apply, ← hη.symplecticFormAt_apply]

theorem IsNondegenerate.isPresymplecticIsotropicMap_iff (hη : η.IsNondegenerate) :
    η.IsPresymplecticIsotropicMap J f ↔ hη.IsIsotropicMap J f := by
  rw [hη.isIsotropicMap_iff_forall]
  exact forall_congr' fun x ↦ bilinFormAt_eq_symplecticFormAt_toBilinForm hη (f x) ▸
    SymplecticForm.toBilinForm_isPresymplecticIsotropic_iff _ _

theorem IsNondegenerate.isPresymplecticLagrangianMap_iff (hη : η.IsNondegenerate) :
    η.IsPresymplecticLagrangianMap J f ↔ hη.IsLagrangianMap J f := by
  rw [hη.isLagrangianMap_iff_forall]
  exact forall_congr' fun x ↦ bilinFormAt_eq_symplecticFormAt_toBilinForm hη (f x) ▸
    SymplecticForm.toBilinForm_isPresymplecticLagrangian_iff _ _

theorem IsNondegenerate.isCoLagrangianMap_iff (hη : η.IsNondegenerate) :
    η.IsCoLagrangianMap J f ↔ hη.IsLagrangianMap J f := by
  rw [hη.isLagrangianMap_iff_forall]
  exact forall_congr' fun x ↦ bilinFormAt_eq_symplecticFormAt_toBilinForm hη (f x) ▸
    SymplecticForm.toBilinForm_isCoLagrangian_iff _ _

section Dimension
variable [FiniteDimensional ℝ E]

theorem IsPresymplecticIsotropicMap.two_mul_finrank_le (h : η.IsPresymplecticIsotropicMap J f)
    {x : N} {k : ℕ} (hk : finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : Function.Injective (mfderiv J I f x)) : 2 * finrank ℝ F ≤ finrank ℝ E + k := by
  have hle := (h x).two_mul_finrank_le
  rwa [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, hk] at hle

theorem IsPresymplecticLagrangianMap.two_mul_finrank (h : η.IsPresymplecticLagrangianMap J f)
    {x : N} {k : ℕ} (hk : finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : Function.Injective (mfderiv J I f x)) : 2 * finrank ℝ F = finrank ℝ E + k := by
  have heq := ((LinearMap.BilinForm.isPresymplecticLagrangian_iff_finrank
    (SmoothForm.isAlt_bilinFormAt η (f x)).isRefl).mp (h x)).2
  rwa [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, hk] at heq

theorem IsPresymplecticIsotropicMap.isPresymplecticLagrangianMap_of_finrank
    (h : η.IsPresymplecticIsotropicMap J f) {k : ℕ}
    (hk : ∀ x, finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : ∀ x, Function.Injective (mfderiv J I f x))
    (hdim : 2 * finrank ℝ F = finrank ℝ E + k) : η.IsPresymplecticLagrangianMap J f := fun x ↦
  (LinearMap.BilinForm.isPresymplecticLagrangian_iff_finrank
    (SmoothForm.isAlt_bilinFormAt η (f x)).isRefl).mpr ⟨h x, by
      rw [LinearMap.finrank_range_of_inj (hinj x), finrank_tangentSpace, finrank_tangentSpace,
        hk x, hdim]⟩

theorem IsPresymplecticIsotropicMap.two_mul_finrank_add_le_of_disjoint_ker
    (h : η.IsPresymplecticIsotropicMap J f) {x : N} {k : ℕ}
    (hk : finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : Function.Injective (mfderiv J I f x))
    (hdisj : Disjoint (LinearMap.range (mfderiv J I f x).toLinearMap)
      (LinearMap.ker (η.bilinFormAt (f x)))) : 2 * finrank ℝ F + k ≤ finrank ℝ E := by
  have hle := (h x).two_mul_finrank_add_le_of_disjoint_ker
    (SmoothForm.isAlt_bilinFormAt η (f x)).isRefl hdisj
  rwa [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, hk] at hle

theorem IsCoLagrangianMap.two_mul_finrank_add (h : η.IsCoLagrangianMap J f) {x : N} {k : ℕ}
    (hk : finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : Function.Injective (mfderiv J I f x)) : 2 * finrank ℝ F + k = finrank ℝ E := by
  have heq := ((LinearMap.BilinForm.isCoLagrangian_iff_finrank
    (SmoothForm.isAlt_bilinFormAt η (f x)).isRefl).mp (h x)).2.2
  rwa [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, hk] at heq

theorem IsPresymplecticIsotropicMap.isCoLagrangianMap_of_finrank
    (h : η.IsPresymplecticIsotropicMap J f) {k : ℕ}
    (hk : ∀ x, finrank ℝ (LinearMap.ker (η.bilinFormAt (f x))) = k)
    (hinj : ∀ x, Function.Injective (mfderiv J I f x))
    (hdisj : ∀ x, Disjoint (LinearMap.range (mfderiv J I f x).toLinearMap)
      (LinearMap.ker (η.bilinFormAt (f x))))
    (hdim : 2 * finrank ℝ F + k = finrank ℝ E) : η.IsCoLagrangianMap J f := fun x ↦
  (LinearMap.BilinForm.isCoLagrangian_iff_finrank
    (SmoothForm.isAlt_bilinFormAt η (f x)).isRefl).mpr ⟨h x, hdisj x, by
      rw [LinearMap.finrank_range_of_inj (hinj x), finrank_tangentSpace, finrank_tangentSpace,
        hk x, hdim]⟩
end Dimension

section Reparametrization
variable {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] {n : ℕ∞ω}

theorem isPresymplecticIsotropicMap_comp_diffeomorph_iff (φ : P ≃ₘ^n⟮K, J⟯ N) (hn : n ≠ 0) :
    η.IsPresymplecticIsotropicMap K (f ∘ φ) ↔ η.IsPresymplecticIsotropicMap J f := by
  simp only [IsPresymplecticIsotropicMap, φ.range_mfderiv_comp_diffeomorph hn, Function.comp_apply]
  exact ⟨fun h y ↦ by obtain ⟨x, rfl⟩ := φ.surjective y; exact h x, fun h x ↦ h (φ x)⟩

theorem isPresymplecticLagrangianMap_comp_diffeomorph_iff (φ : P ≃ₘ^n⟮K, J⟯ N) (hn : n ≠ 0) :
    η.IsPresymplecticLagrangianMap K (f ∘ φ) ↔ η.IsPresymplecticLagrangianMap J f := by
  simp only [IsPresymplecticLagrangianMap, φ.range_mfderiv_comp_diffeomorph hn, Function.comp_apply]
  exact ⟨fun h y ↦ by obtain ⟨x, rfl⟩ := φ.surjective y; exact h x, fun h x ↦ h (φ x)⟩

theorem isCoLagrangianMap_comp_diffeomorph_iff (φ : P ≃ₘ^n⟮K, J⟯ N) (hn : n ≠ 0) :
    η.IsCoLagrangianMap K (f ∘ φ) ↔ η.IsCoLagrangianMap J f := by
  simp only [IsCoLagrangianMap, φ.range_mfderiv_comp_diffeomorph hn, Function.comp_apply]
  exact ⟨fun h y ↦ by obtain ⟨x, rfl⟩ := φ.surjective y; exact h x, fun h x ↦ h (φ x)⟩
end Reparametrization
end SubmanifoldPredicates

/-! ### 4. Submersion kernel descent and coisotropy criteria -/

section SubmersionAndCoisotropy
variable {E H M F H' Q E₀ H₀ Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace Z] [ChartedSpace H₀ Z] [IsManifold I₀ ∞ Z]

private theorem finrank_comap_of_surjective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) (S : Submodule ℝ W) :
    finrank ℝ (S.comap f) = finrank ℝ S + finrank ℝ (LinearMap.ker f) := by
  let g : S.comap f →ₗ[ℝ] W := f.domRestrict (S.comap f)
  have hrange : LinearMap.range g = S := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, LinearMap.range_eq_top.mpr hf,
      top_inf_eq]
  have hker : (LinearMap.ker g).map (S.comap f).subtype = LinearMap.ker f := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    exact ⟨fun ⟨⟨a, _⟩, ha, hav⟩ ↦ hav ▸ ha, fun hv ↦ ⟨⟨v, by simp [hv]⟩, hv, rfl⟩⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, ← Submodule.finrank_map_subtype_eq (S.comap f) (LinearMap.ker g), hker] at h1
  exact h1.symm

/-- **Kernel rank under a surjective submersion.** If `p : Z → Q` has surjective differential at
`z` and `p^* η = ξ`, then `dim ker η_(p z) + dim ker dp_z = dim ker ξ_z`. -/
theorem finrank_ker_bilinFormAt_add_finrank_ker_mfderiv [FiniteDimensional ℝ E₀]
    {η : SmoothTwoForm J Q} {ξ : SmoothTwoForm I₀ Z} {p : Z → Q}
    (hp : ContMDiff I₀ J ∞ p) (hpeq : SmoothForm.mpullback p hp η = ξ)
    {z : Z} (hdp : Function.Surjective (mfderiv I₀ J p z)) :
    finrank ℝ (LinearMap.ker (η.bilinFormAt (p z))) +
        finrank ℝ (LinearMap.ker (mfderiv I₀ J p z).toLinearMap) =
      finrank ℝ (LinearMap.ker (ξ.bilinFormAt z)) := by
  subst hpeq
  rw [ker_bilinFormAt_mpullback hp η hdp,
    finrank_comap_of_surjective (mfderiv I₀ J p z).toLinearMap hdp]

/-- **Presymplectic descent along a surjective submersion.** If `p : Z → Q` is smooth and
surjective with surjective differentials, `p^* η = ξ`, and `ξ` is presymplectic of kernel
rank `k`, then `η` is presymplectic of kernel rank `k - (dim Z - dim Q)`. -/
theorem IsPresymplectic.of_mpullback_eq [FiniteDimensional ℝ E₀]
    {η : SmoothTwoForm J Q} {ξ : SmoothTwoForm I₀ Z} {p : Z → Q}
    (hp : ContMDiff I₀ J ∞ p) (hsurj : Function.Surjective p)
    (hdp : ∀ z, Function.Surjective (mfderiv I₀ J p z))
    (hpeq : SmoothForm.mpullback p hp η = ξ) {k : ℕ} (hξ : ξ.IsPresymplectic k) :
    η.IsPresymplectic (k - (finrank ℝ E₀ - finrank ℝ F)) := by
  refine ⟨(SmoothForm.isClosed_mpullback_iff_of_surjective hp hsurj hdp).mp
    (hpeq ▸ hξ.isClosed), fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj q
  have := finrank_ker_bilinFormAt_add_finrank_ker_mfderiv hp hpeq (hdp z)
  have h2 := LinearMap.finrank_range_add_finrank_ker (mfderiv I₀ J p z).toLinearMap
  rw [LinearMap.range_eq_top.mpr (hdp z), finrank_top, finrank_tangentSpace,
    finrank_tangentSpace] at h2
  have := hξ.finrank_ker z; omega

/-- Pullback of a closed nondegenerate two-form along a coisotropic immersion is presymplectic
of kernel rank `dim M - dim Q`. -/
theorem IsNondegenerate.IsCoisotropicMap.isPresymplectic_mpullback [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {f : Q → M}
    (hσc : σ.IsClosed) (h : hσ.IsCoisotropicMap J f) (hi : IsImmersion J I ∞ f)
    (hf : ContMDiff J I ∞ f) :
    SmoothTwoForm.IsPresymplectic (SmoothForm.mpullback f hf σ) (finrank ℝ E - finrank ℝ F) :=
  ⟨hσc.mpullback f hf, h.finrank_ker_bilinFormAt_mpullback hi hf⟩

/-- Pullback of a closed nondegenerate two-form along a coisotropic embedding is presymplectic
of kernel rank `dim M - dim Q`. -/
theorem IsNondegenerate.IsCoisotropicEmbedding.isPresymplectic_mpullback [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {f : Q → M}
    (hσc : σ.IsClosed) (h : hσ.IsCoisotropicEmbedding J f) (hf : ContMDiff J I ∞ f) :
    SmoothTwoForm.IsPresymplectic (SmoothForm.mpullback f hf σ) (finrank ℝ E - finrank ℝ F) :=
  h.isCoisotropicMap.isPresymplectic_mpullback hσc h.isImmersion hf

/-- **Manifold coisotropy rank criterion.** A smooth map `f : Q → M` with injective differentials
into `(M, σ)` is coisotropic iff `dim ker (f^* σ)_q + dim Q = dim M` at every `q ∈ Q`. -/
theorem IsNondegenerate.isCoisotropicMap_iff_finrank_ker_mpullback_add
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {f : Q → M}
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    hσ.IsCoisotropicMap J f ↔
      ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) +
          finrank ℝ F = finrank ℝ E := by
  rw [hσ.isCoisotropicMap_iff]
  refine forall_congr' fun q ↦ ?_
  have hσq : ∀ v w : TangentSpace J q,
      hσ.symplecticFormAt (f q) ((mfderiv J I f q).toLinearMap v)
          ((mfderiv J I f q).toLinearMap w) =
        (SmoothForm.mpullback f hf σ).bilinFormAt q v w := fun _ _ ↦ by
    simp only [ContinuousLinearMap.coe_coe, IsNondegenerate.symplecticFormAt_apply,
      SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
  simpa only [finrank_tangentSpace] using
    (hσ.symplecticFormAt (f q)).isCoisotropic_range_iff_finrank_ker_add (hinj q) hσq

/-- **Reduced coisotropy criterion.** Let `ι : Q → M` have injective differentials into `(M, σ)`
and `p : Z → Q` be a surjective submersion pulling `ι^* σ` back to `ξ`. Then `ι` is coisotropic
iff `dim ker ξ_z + 2 * dim Q = dim M + dim Z` for every `z ∈ Z`. -/
theorem IsNondegenerate.isCoisotropicMap_iff_of_submersion_mpullback_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀]
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {ι : Q → M} {p : Z → Q}
    {ξ : SmoothTwoForm I₀ Z} (hι : ContMDiff J I ∞ ι)
    (hι_inj : ∀ q, Function.Injective (mfderiv J I ι q))
    (hp : ContMDiff I₀ J ∞ p) (hsurj : Function.Surjective p)
    (hdp : ∀ z, Function.Surjective (mfderiv I₀ J p z))
    (hpeq : SmoothForm.mpullback p hp (SmoothForm.mpullback ι hι σ) = ξ) :
    hσ.IsCoisotropicMap J ι ↔
      ∀ z, finrank ℝ (LinearMap.ker (ξ.bilinFormAt z)) + 2 * finrank ℝ F =
        finrank ℝ E + finrank ℝ E₀ := by
  rw [hσ.isCoisotropicMap_iff_finrank_ker_mpullback_add hι hι_inj]
  have hrel (z : Z) :
      finrank ℝ (LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt (p z))) +
          finrank ℝ E₀ =
        finrank ℝ (LinearMap.ker (ξ.bilinFormAt z)) + finrank ℝ F := by
    have := finrank_ker_bilinFormAt_add_finrank_ker_mfderiv hp hpeq (hdp z)
    have h2 := LinearMap.finrank_range_add_finrank_ker (mfderiv I₀ J p z).toLinearMap
    rw [LinearMap.range_eq_top.mpr (hdp z), finrank_top, finrank_tangentSpace,
      finrank_tangentSpace] at h2
    omega
  refine ⟨fun h z ↦ by have := h (p z); have := hrel z; omega, fun h q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj q; have := h z; have := hrel z; omega
end SubmersionAndCoisotropy

/-! ### 5. Clean intersection of Lagrangian and coisotropic submanifolds -/

section CleanIntersection
variable {E H M F H' N FX HX X FY HY Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedAddCommGroup FX] [NormedSpace ℝ FX] [TopologicalSpace HX]
  {JX : ModelWithCorners ℝ FX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup FY] [NormedSpace ℝ FY] [TopologicalSpace HY]
  {JY : ModelWithCorners ℝ FY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- **Manifold clean intersection orthogonal identity.** For a smooth coisotropic map
`iN : N → M` with injective differential at `j y`, a Lagrangian map `iX : X → M`, and a clean
intersection `d(iN)(im dj_y) = im d(iN)_(j y) ∩ im d(iX)_(k y)`, we have
`(im dj_y)^(iN^* σ) = im dj_y ⊔ ker (iN^* σ)_(j y)`. -/
theorem IsNondegenerate.orthogonal_range_eq_sup_ker_of_clean_intersection
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {iN : N → M} (hiN : ContMDiff J I ∞ iN) (hN : hσ.IsCoisotropicMap J iN)
    {iX : X → M} (hX : hσ.IsLagrangianMap JX iX)
    {j : Y → N} {k : Y → X} {y : Y} (hcomp : iN (j y) = iX (k y))
    (hinj : Function.Injective (mfderiv J I iN (j y)))
    (hclean : (LinearMap.range (mfderiv JY J j y).toLinearMap).map
        (mfderiv J I iN (j y)).toLinearMap =
      LinearMap.range (mfderiv J I iN (j y)).toLinearMap ⊓
        LinearMap.range (mfderiv JX I iX (k y)).toLinearMap) :
    ((SmoothForm.mpullback iN hiN σ).bilinFormAt (j y)).orthogonal
        (LinearMap.range (mfderiv JY J j y).toLinearMap) =
      LinearMap.range (mfderiv JY J j y).toLinearMap ⊔
        LinearMap.ker ((SmoothForm.mpullback iN hiN σ).bilinFormAt (j y)) := by
  let diN := (mfderiv J I iN (j y)).toLinearMap
  let L : Submodule ℝ (TangentSpace I (iN (j y))) :=
    LinearMap.range (mfderiv JX I iX (k y)).toLinearMap
  have hW : LinearMap.range (mfderiv JY J j y).toLinearMap = L.comap diN :=
    Submodule.map_injective_of_injective hinj (by rw [hclean, Submodule.map_comap_eq])
  have hL : (hσ.symplecticFormAt (iN (j y))).IsLagrangian L := by
    have hXk := hσ.isLagrangianMap_iff_forall.mp hX (k y); rwa [hcomp]
  have hσy : ∀ u v : TangentSpace J (j y),
      hσ.symplecticFormAt (iN (j y)) (diN u) (diN v) =
        (SmoothForm.mpullback iN hiN σ).bilinFormAt (j y) u v := fun _ _ ↦ by
    simp only [diN, ContinuousLinearMap.coe_coe, IsNondegenerate.symplecticFormAt_apply,
      SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
  rw [hW]
  exact SymplecticForm.orthogonal_comap_eq_sup_ker_of_isLagrangian_of_isCoisotropic
    (σ := hσ.symplecticFormAt (iN (j y))) hinj hσy (hσ.isCoisotropicMap_iff.mp hN (j y)) hL

/-- **Clean intersection co-Lagrangian criterion for maps.** -/
theorem IsNondegenerate.isCoLagrangianMap_of_clean_intersection_iff
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {iN : N → M} (hiN : ContMDiff J I ∞ iN) (hN : hσ.IsCoisotropicMap J iN)
    {iX : X → M} (hX : hσ.IsLagrangianMap JX iX)
    {j : Y → N} {k : Y → X} (hcomp : ∀ y, iN (j y) = iX (k y))
    (hinj : ∀ y, Function.Injective (mfderiv J I iN (j y)))
    (hclean : ∀ y, (LinearMap.range (mfderiv JY J j y).toLinearMap).map
        (mfderiv J I iN (j y)).toLinearMap =
      LinearMap.range (mfderiv J I iN (j y)).toLinearMap ⊓
        LinearMap.range (mfderiv JX I iX (k y)).toLinearMap) :
    SmoothTwoForm.IsCoLagrangianMap (SmoothForm.mpullback iN hiN σ) JY j ↔
      ∀ y, Disjoint (LinearMap.range (mfderiv JY J j y).toLinearMap)
        (LinearMap.ker ((SmoothForm.mpullback iN hiN σ).bilinFormAt (j y))) :=
  ⟨fun h y ↦ h.disjoint_ker y, fun hdisj y ↦
    ⟨hσ.orthogonal_range_eq_sup_ker_of_clean_intersection hiN hN hX (hcomp y) (hinj y) (hclean y),
      hdisj y⟩⟩

/-- **Clean intersection co-Lagrangian criterion for smooth embeddings.** -/
theorem IsNondegenerate.isCoLagrangianEmbedding_of_clean_intersection_iff
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {iN : N → M} (hiN : ContMDiff J I ∞ iN) (hN : hσ.IsCoisotropicMap J iN)
    {iX : X → M} (hX : hσ.IsLagrangianMap JX iX)
    {j : Y → N} {k : Y → X} (hj : Manifold.IsSmoothEmbedding JY J ∞ j)
    (hcomp : ∀ y, iN (j y) = iX (k y))
    (hinj : ∀ y, Function.Injective (mfderiv J I iN (j y)))
    (hclean : ∀ y, (LinearMap.range (mfderiv JY J j y).toLinearMap).map
        (mfderiv J I iN (j y)).toLinearMap =
      LinearMap.range (mfderiv J I iN (j y)).toLinearMap ⊓
        LinearMap.range (mfderiv JX I iX (k y)).toLinearMap) :
    SmoothTwoForm.IsCoLagrangianEmbedding (SmoothForm.mpullback iN hiN σ) JY j ↔
      ∀ y, Disjoint (LinearMap.range (mfderiv JY J j y).toLinearMap)
        (LinearMap.ker ((SmoothForm.mpullback iN hiN σ).bilinFormAt (j y))) := by
  rw [isCoLagrangianEmbedding_iff_of_isSmoothEmbedding hj]
  exact hσ.isCoLagrangianMap_of_clean_intersection_iff hiN hN hX hcomp hinj hclean

/-- Where the infinitesimal orbits of a moment map are isotropic, `ker dμ_x` is coisotropic. -/
theorem IsMomentMap.isCoisotropic_ker_differential_of_orbit_isotropic
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {a : InfinitesimalAction 𝔤 I M}
    {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ) {x : M}
    (hiso : ∀ Z Z' : 𝔤, SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) = 0) :
    (hσ.symplecticFormAt x).IsCoisotropic (LinearMap.ker (hμ.differential x)) := by
  have horth : LinearMap.ker (hμ.differential x) =
      (hσ.symplecticFormAt x).orthogonal (a.orbitTangent x) := by
    rw [hμ.ker_differential, SymplecticForm.orthogonal_def,
      bilinFormAt_eq_symplecticFormAt_toBilinForm hσ x]
  rw [horth, SymplecticForm.isCoisotropic_iff_le, (hσ.symplecticFormAt x).orthogonal_orthogonal]
  intro v hv
  obtain ⟨Z, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff a x).mp hv
  exact SymplecticForm.mem_orthogonal_iff.mpr fun w hw ↦ by
    obtain ⟨Z', rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff a x).mp hw
    simpa only [IsNondegenerate.symplecticFormAt_apply] using hiso Z' Z

/-- A half-dimensional regular level of a moment map with isotropic orbits is Lagrangian. -/
theorem IsMomentMap.isLagrangianMap_of_range_eq_ker_differential
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {a : InfinitesimalAction 𝔤 I M}
    {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ) {iX : X → M}
    (hrange : ∀ x, LinearMap.range (mfderiv JX I iX x).toLinearMap =
      LinearMap.ker (hμ.differential (iX x)))
    (hiso : ∀ x (Z Z' : 𝔤), SmoothBundleForm.eval₂ σ (iX x) (a Z (iX x)) (a Z' (iX x)) = 0)
    (hinj : ∀ x, Function.Injective (mfderiv JX I iX x))
    (hdim : 2 * finrank ℝ FX = finrank ℝ E) : hσ.IsLagrangianMap JX iX :=
  hσ.isLagrangianMap_iff_forall.mpr fun x ↦
    (hrange x ▸ hμ.isCoisotropic_ker_differential_of_orbit_isotropic hσ
      (hiso x)).isLagrangian_of_finrank (by
      rw [LinearMap.finrank_range_of_inj (hinj x), finrank_tangentSpace,
        finrank_tangentSpace, hdim])

/-- **Moment-map level clean intersection corollary.** A half-dimensional regular level of a
moment map with isotropic orbits intersecting a coisotropic submanifold `N` cleanly is
co-Lagrangian in `(N, iN^* σ)` iff its tangent spaces are disjoint from `ker (iN^* σ)`. -/
theorem IsMomentMap.isCoLagrangianMap_of_level_clean_intersection_iff
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {a : InfinitesimalAction 𝔤 I M}
    {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {iN : N → M} (hiN : ContMDiff J I ∞ iN) (hN : hσ.IsCoisotropicMap J iN)
    {iX : X → M}
    (hrange : ∀ x, LinearMap.range (mfderiv JX I iX x).toLinearMap =
      LinearMap.ker (hμ.differential (iX x)))
    (hiso : ∀ x (Z Z' : 𝔤), SmoothBundleForm.eval₂ σ (iX x) (a Z (iX x)) (a Z' (iX x)) = 0)
    (hiX_inj : ∀ x, Function.Injective (mfderiv JX I iX x))
    (hdim : 2 * finrank ℝ FX = finrank ℝ E)
    {j : Y → N} {k : Y → X} (hcomp : ∀ y, iN (j y) = iX (k y))
    (hiN_inj : ∀ y, Function.Injective (mfderiv J I iN (j y)))
    (hclean : ∀ y, (LinearMap.range (mfderiv JY J j y).toLinearMap).map
        (mfderiv J I iN (j y)).toLinearMap =
      LinearMap.range (mfderiv J I iN (j y)).toLinearMap ⊓
        LinearMap.range (mfderiv JX I iX (k y)).toLinearMap) :
    SmoothTwoForm.IsCoLagrangianMap (SmoothForm.mpullback iN hiN σ) JY j ↔
      ∀ y, Disjoint (LinearMap.range (mfderiv JY J j y).toLinearMap)
        (LinearMap.ker ((SmoothForm.mpullback iN hiN σ).bilinFormAt (j y))) :=
  hσ.isCoLagrangianMap_of_clean_intersection_iff hiN hN
    (hμ.isLagrangianMap_of_range_eq_ker_differential hσ hrange hiso hiX_inj hdim)
    hcomp hiN_inj hclean
end CleanIntersection

/-! ### 6. Symplectic submanifolds via presymplectic sections -/

section SymplecticSections
variable {EN HN N EB HB B ET HT MT ES HS S EZ HZ Z : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace MT] [ChartedSpace HT MT] [IsManifold IT ∞ MT]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]

private theorem mpullback_comp_twoForm {f : S → N} {g : N → B}
    (hf : ContMDiff IS IN ∞ f) (hg : ContMDiff IN IB ∞ g) (σB : SmoothTwoForm IB B) :
    SmoothForm.mpullback (g ∘ f) (hg.comp hf) σB =
      SmoothForm.mpullback f hf (SmoothForm.mpullback g hg σB) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact TauCeti.mpullback_comp (hf.mdifferentiable (by simp))
    (hg.mdifferentiable (by simp)) σB.1

/-- **Descending a pullback identity along a surjective submersion.** If `pN : Z → N` is smooth
and surjective with surjective differentials, `π ∘ pN = pB`, and `pN^* η = pB^* σB`, then
`π^* σB = η`. -/
theorem mpullback_eq_of_comp_mpullback_eq {pN : Z → N} {pB : Z → B} {π : N → B}
    {η : SmoothTwoForm IN N} {σB : SmoothTwoForm IB B}
    (hpN : ContMDiff IZ IN ∞ pN) (hpB : ContMDiff IZ IB ∞ pB) (hπ : ContMDiff IN IB ∞ π)
    (hsurj : Function.Surjective pN) (hdpN : ∀ z, Function.Surjective (mfderiv IZ IN pN z))
    (hcomp : π ∘ pN = pB)
    (hpb : SmoothForm.mpullback pN hpN η = SmoothForm.mpullback pB hpB σB) :
    SmoothForm.mpullback π hπ σB = η := by
  apply SmoothForm.mpullback_injective_of_surjective hpN hsurj hdpN
  rw [hpb, ← mpullback_comp_twoForm hpN hπ σB]; subst hcomp; rfl

/-- **Symplectic tangent images via presymplectic sections.** If `ι^* σT = π^* σB`, then for any
smooth `s : S → N`, `ι ∘ s` has symplectic tangent images and injective differentials iff
`π ∘ s` does. -/
theorem IsNondegenerate.hasSymplecticTangentImages_comp_of_mpullback_eq
    {σB : SmoothTwoForm IB B} (hσB : σB.IsNondegenerate)
    {σT : SmoothTwoForm IT MT} (hσT : σT.IsNondegenerate)
    {π : N → B} {ι : N → MT} {s : S → N}
    (hπ : ContMDiff IN IB ∞ π) (hι : ContMDiff IN IT ∞ ι) (hs : ContMDiff IS IN ∞ s)
    (hpb : SmoothForm.mpullback ι hι σT = SmoothForm.mpullback π hπ σB) :
    (hσT.HasSymplecticTangentImages IS (ι ∘ s) ∧
        ∀ x, Function.Injective (mfderiv IS IT (ι ∘ s) x)) ↔
      (hσB.HasSymplecticTangentImages IS (π ∘ s) ∧
        ∀ x, Function.Injective (mfderiv IS IB (π ∘ s) x)) := by
  rw [← hσT.isNondegenerate_mpullback_iff (hι.comp hs),
    ← hσB.isNondegenerate_mpullback_iff (hπ.comp hs),
    mpullback_comp_twoForm hs hι σT, mpullback_comp_twoForm hs hπ σB, hpb]

/-- **Symplectic submanifold embeddings via presymplectic sections.** If `ι^* σT = π^* σB` with
`ι` a smooth topological embedding into finite-dimensional boundaryless `MT`, and `s : S → N` is
smooth with `π ∘ s` a symplectic submanifold embedding into `(B, σB)`, then `ι ∘ s` is a
symplectic submanifold embedding into `(MT, σT)`. -/
theorem IsNondegenerate.isSymplecticSubmanifoldEmbedding_comp_of_mpullback_eq
    [FiniteDimensional ℝ ET] [IS.Boundaryless] [IT.Boundaryless]
    {σB : SmoothTwoForm IB B} (hσB : σB.IsNondegenerate)
    {σT : SmoothTwoForm IT MT} (hσT : σT.IsNondegenerate)
    {π : N → B} {ι : N → MT} {s : S → N}
    (hπ : ContMDiff IN IB ∞ π) (hι : ContMDiff IN IT ∞ ι) (hι_emb : Topology.IsEmbedding ι)
    (hs : ContMDiff IS IN ∞ s)
    (hpb : SmoothForm.mpullback ι hι σT = SmoothForm.mpullback π hπ σB)
    (hπs : hσB.IsSymplecticSubmanifoldEmbedding IS (π ∘ s)) :
    hσT.IsSymplecticSubmanifoldEmbedding IS (ι ∘ s) := by
  have htan := (hσB.hasSymplecticTangentImages_comp_of_mpullback_eq hσT hπ hι hs hpb).mpr
    ⟨hπs.hasSymplecticTangentImages, hπs.isImmersion.mfderiv_injective (by simp)⟩
  exact ⟨(hι.comp hs).isImmersion_of_injective_mfderiv (by simp) htan.2,
    hι_emb.comp (Topology.IsEmbedding.of_comp hs.continuous hπ.continuous hπs.isEmbedding), htan.1⟩
end SymplecticSections

end TauCeti.SmoothTwoForm

/-! ### 7. Concrete `[Nontrivial]` presymplectic witnesses -/

namespace LinearMap.BilinForm

/-- Standard presymplectic form on `(ℝ × ℝ) × ℝ` with 1-dimensional kernel `{(0, 0)} × ℝ`. -/
noncomputable def presympModelForm : LinearMap.BilinForm ℝ ((ℝ × ℝ) × ℝ) :=
  (TauCeti.stdSymplecticForm (V := ℝ)).toBilinForm.comp
    (LinearMap.fst ℝ (ℝ × ℝ) ℝ) (LinearMap.fst ℝ (ℝ × ℝ) ℝ)

theorem presympModelForm_def :
    presympModelForm = (TauCeti.stdSymplecticForm (V := ℝ)).toBilinForm.comp
      (LinearMap.fst ℝ (ℝ × ℝ) ℝ) (LinearMap.fst ℝ (ℝ × ℝ) ℝ) := rfl

@[simp, grind =] theorem presympModelForm_apply (x y : (ℝ × ℝ) × ℝ) :
    presympModelForm x y = x.1.1 * y.1.2 - x.1.2 * y.1.1 := by
  simp [presympModelForm, TauCeti.stdSymplecticForm_apply]; ring

theorem isAlt_presympModelForm : presympModelForm.IsAlt := fun _ ↦ by
  simp [presympModelForm_apply]; ring

/-- The kernel of `presympModelForm` is the degenerate factor `{(0, 0)} × ℝ`. -/
theorem ker_presympModelForm :
    LinearMap.ker presympModelForm = (⊥ : Submodule ℝ (ℝ × ℝ)).prod ⊤ := by
  ext ⟨⟨a, b⟩, t⟩
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, presympModelForm_apply,
    Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ _ ↦ by simp [ha, hb]⟩
  have h1 := h ((0, 1), 0); have h2 := h ((1, 0), 0)
  simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2; exact ⟨h1, h2⟩

theorem finrank_ker_presympModelForm : finrank ℝ (LinearMap.ker presympModelForm) = 1 := by
  let e : ℝ ≃ₗ[ℝ] LinearMap.ker presympModelForm :=
    { toFun := fun t ↦ ⟨((0, 0), t), by rw [ker_presympModelForm]; simp⟩
      invFun := fun v ↦ v.1.2
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨a, b⟩, t⟩, hv⟩ ↦ by
        rw [ker_presympModelForm, Submodule.mem_prod, Submodule.mem_bot, Prod.ext_iff] at hv
        simp only [Prod.fst_zero, Prod.snd_zero] at hv; ext <;> simp [hv.1.1, hv.1.2] }
  rw [← e.finrank_eq, Module.finrank_self]

/-- A 1-dimensional co-Lagrangian subspace `ℝ × {0} × {0}` transverse to the kernel. -/
def presympModelCoLag : Submodule ℝ ((ℝ × ℝ) × ℝ) := ((⊤ : Submodule ℝ ℝ).prod ⊥).prod ⊥

/-- A 2-dimensional presymplectic Lagrangian subspace `ℝ × {0} × ℝ` containing the kernel. -/
def presympModelLag : Submodule ℝ ((ℝ × ℝ) × ℝ) := ((⊤ : Submodule ℝ ℝ).prod ⊥).prod ⊤

/-- A 2-dimensional symplectic (hence non-isotropic) subspace `ℝ × ℝ × {0}`. -/
def presympModelNonIso : Submodule ℝ ((ℝ × ℝ) × ℝ) := (⊤ : Submodule ℝ (ℝ × ℝ)).prod ⊥

private theorem orthogonal_presympModelCoLag :
    presympModelForm.orthogonal presympModelCoLag = presympModelLag := by
  ext ⟨⟨a, b⟩, t⟩
  simp only [mem_orthogonal_iff, presympModelCoLag, presympModelLag, Submodule.mem_prod,
    Submodule.mem_top, Submodule.mem_bot, true_and, and_true, presympModelForm_apply]
  exact ⟨fun h ↦ by simpa using h ((1, 0), 0) ⟨rfl, rfl⟩,
    fun hb ⟨⟨c, d⟩, u⟩ ⟨hd, _⟩ ↦ by dsimp at hd; simp [hb, hd]⟩

/-- `presympModelCoLag` is co-Lagrangian for `presympModelForm`. -/
theorem isCoLagrangian_presympModelCoLag : presympModelForm.IsCoLagrangian presympModelCoLag := by
  refine ⟨?_, ?_⟩
  · rw [orthogonal_presympModelCoLag, ker_presympModelForm]
    ext ⟨⟨a, b⟩, t⟩
    simp only [presympModelLag, presympModelCoLag, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and, and_true, Submodule.mem_sup]
    refine ⟨fun hb ↦ ⟨((a, 0), 0), ⟨rfl, rfl⟩, ((0, 0), t), rfl, by ext <;> simp [hb]⟩, ?_⟩
    rintro ⟨⟨⟨a₁, b₁⟩, t₁⟩, ⟨hb₁, _⟩, ⟨⟨a₂, b₂⟩, t₂⟩, h2, hsum⟩
    have hb₂ : b₂ = 0 := congrArg Prod.snd h2
    have hsum_b : b₁ + b₂ = b := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) hsum; linarith
  · rw [ker_presympModelForm, Submodule.disjoint_def]
    rintro ⟨⟨a, b⟩, t⟩ h1 h2
    simp only [presympModelCoLag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      true_and, and_true] at h1 h2
    exact Prod.ext h2 h1.2

/-- `presympModelCoLag` is not presymplectic Lagrangian. -/
theorem not_isPresymplecticLagrangian_presympModelCoLag :
    ¬ presympModelForm.IsPresymplecticLagrangian presympModelCoLag := fun h ↦ by
  have hmem : ((0, 0), (1 : ℝ)) ∈ presympModelCoLag :=
    h.ker_le isAlt_presympModelForm.isRefl (by rw [ker_presympModelForm]; simp)
  simp [presympModelCoLag] at hmem

/-- `presympModelLag` is presymplectic Lagrangian for `presympModelForm`. -/
theorem isPresymplecticLagrangian_presympModelLag :
    presympModelForm.IsPresymplecticLagrangian presympModelLag := by
  ext ⟨⟨a, b⟩, t⟩
  simp only [mem_orthogonal_iff, presympModelLag, Submodule.mem_prod, Submodule.mem_top,
    Submodule.mem_bot, true_and, and_true, presympModelForm_apply]
  exact ⟨fun h ↦ by simpa using h ((1, 0), 0) rfl,
    fun hb ⟨⟨c, d⟩, u⟩ hd ↦ by dsimp at hd; simp [hb, hd]⟩

/-- `presympModelLag` is not co-Lagrangian. -/
theorem not_isCoLagrangian_presympModelLag :
    ¬ presympModelForm.IsCoLagrangian presympModelLag := fun h ↦ by
  have h0 : (((0, 0), (1 : ℝ)) : (ℝ × ℝ) × ℝ) = 0 := Submodule.disjoint_def.mp h.disjoint_ker _
    (by simp [presympModelLag]) (by rw [ker_presympModelForm]; simp)
  exact one_ne_zero (congrArg Prod.snd h0)

/-- `presympModelNonIso` is not isotropic (hence neither Lagrangian nor co-Lagrangian). -/
theorem not_isPresymplecticIsotropic_presympModelNonIso :
    ¬ presympModelForm.IsPresymplecticIsotropic presympModelNonIso := fun h ↦ by
  have h0 := (isPresymplecticIsotropic_iff.mp h) ((1, 0), 0) (by simp [presympModelNonIso])
    ((0, 1), 0) (by simp [presympModelNonIso])
  simp [presympModelForm_apply] at h0

end LinearMap.BilinForm

namespace TauCeti.SmoothTwoForm

/-- Constant presymplectic two-form of kernel rank `1` on `(ℝ × ℝ) × ℝ`. -/
noncomputable def presympModelTwoForm :
    SmoothTwoForm (modelWithCornersSelf ℝ ((ℝ × ℝ) × ℝ)) ((ℝ × ℝ) × ℝ) :=
  SmoothTwoForm.const LinearMap.BilinForm.presympModelForm.toContinuousBilinearMap

/-- `presympModelTwoForm` is presymplectic of kernel rank `1` (and hence not symplectic). -/
theorem isPresymplectic_presympModelTwoForm : presympModelTwoForm.IsPresymplectic 1 := by
  refine ⟨SmoothTwoForm.isClosed_const _, fun x ↦ ?_⟩
  let e : TangentSpace (modelWithCornersSelf ℝ ((ℝ × ℝ) × ℝ)) x ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (NormedSpace.fromTangentSpace x).toLinearEquiv
  have heval (u w : TangentSpace (modelWithCornersSelf ℝ ((ℝ × ℝ) × ℝ)) x) :
      SmoothBundleForm.eval₂ presympModelTwoForm x u w =
        LinearMap.BilinForm.presympModelForm (e u) (e w) :=
    (SmoothTwoForm.const_apply LinearMap.BilinForm.presympModelForm.toContinuousBilinearMap
      LinearMap.BilinForm.isAlt_presympModelForm x u w).trans rfl
  have hker : LinearMap.ker (presympModelTwoForm.bilinFormAt x) =
      (LinearMap.ker LinearMap.BilinForm.presympModelForm).comap e.toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.ext_iff, LinearMap.zero_apply,
      SmoothForm.bilinFormAt_apply, LinearEquiv.coe_coe, heval]
    exact ⟨fun hv w ↦ by simpa [e] using hv (e.symm w), fun hv w ↦ hv (e w)⟩
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    LinearMap.BilinForm.finrank_ker_presympModelForm]

theorem not_isSymplectic_presympModelTwoForm : ¬ presympModelTwoForm.IsSymplectic := fun h ↦ by
  have := h.isPresymplectic_zero.finrank_ker 0
  have := isPresymplectic_presympModelTwoForm.finrank_ker 0; omega

end TauCeti.SmoothTwoForm
