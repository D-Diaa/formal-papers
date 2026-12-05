module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Convex.Cone.Face.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Exposed Faces, Minimal Faces, Relative Interiors, and Facial Exposedness of Cones

This module develops the facial geometry and duality theory of pointed and proper convex cones in
real inner product spaces under standard Lean axioms: inner duals, orthogonal complements, and
exposing hyperplanes (`PointedCone.innerDual`, `PointedCone.orthSubmodule`,
`PointedCone.exposeBy`, `PointedCone.Exposes`, `PointedCone.IsExposedFaceOf`,
`PointedCone.IsFaciallyExposed`, `LinearEquiv.isFaciallyExposed_iff`); midpoint, span,
dimension-drop, and minimal-face API (`PointedCone.isFaceOf_iff_midpoint`,
`PointedCone.IsFaceOf.coe_eq_inter_span`, `PointedCone.minimalFace`); Rockafellar's
relative-interior calculus and the Borwein–Wolkowicz proper exposed face theorem
(`Convex.mem_intrinsicInterior_iff`, `LinearMap.intrinsicInterior_image_eq`,
`Convex.intrinsicInterior_iInter`, `PointedCone.IsFaceOf.exists_isExposedFaceOf_lt`,
`PointedCone.strictFeasible_xor_exists_exposing`); and facial exposedness of
`ProperCone.nonnegOrthant` and `ProperCone.psdCone` together with `ProperCone.teardropCone`.

## Formalization notes

None.
-/

public section
open scoped InnerProductSpace Matrix

namespace PointedCone
section InnerDualAndExpose
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner dual pointed cone $\{y \in E : \forall x \in s,\; 0 \le \langle x, y \rangle\}$. -/
noncomputable def innerDual (s : Set E) : PointedCone ℝ E := PointedCone.dual (innerₗ E) s

lemma innerDual_def (s : Set E) :
    PointedCone.innerDual s = PointedCone.dual (innerₗ E) s := by rfl

@[simp, grind =] lemma mem_innerDual_iff {s : Set E} {y : E} :
    y ∈ PointedCone.innerDual s ↔ ∀ ⦃x : E⦄, x ∈ s → 0 ≤ ⟪x, y⟫_ℝ := by rfl

lemma mem_innerDual_iff_inner_right {s : Set E} {y : E} :
    y ∈ PointedCone.innerDual s ↔ ∀ ⦃x : E⦄, x ∈ s → 0 ≤ ⟪y, x⟫_ℝ := by
  simp_rw [mem_innerDual_iff, real_inner_comm]

theorem innerDual_anti {s t : Set E} (h : t ⊆ s) :
    PointedCone.innerDual s ≤ PointedCone.innerDual t := PointedCone.dual_anti h

theorem toPointedCone_properCone_innerDual [CompleteSpace E] (s : Set E) :
    (ProperCone.innerDual s : PointedCone ℝ E) = PointedCone.innerDual s := by rfl

theorem coe_innerDual_eq_properCone_innerDual [CompleteSpace E] (s : Set E) :
    (PointedCone.innerDual s : Set E) = (ProperCone.innerDual s : Set E) := by rfl

/-- The orthogonal complement submodule $(\mathrm{span}_{\mathbb{R}} s)^\perp$ of `s : Set E`. -/
noncomputable def orthSubmodule (s : Set E) : Submodule ℝ E := (Submodule.span ℝ s)ᗮ

lemma orthSubmodule_def (s : Set E) :
    PointedCone.orthSubmodule s = (Submodule.span ℝ s)ᗮ := by rfl

@[simp, grind =] lemma mem_orthSubmodule_iff {s : Set E} {y : E} :
    y ∈ PointedCone.orthSubmodule s ↔ ∀ x ∈ s, ⟪x, y⟫_ℝ = 0 := by
  rw [orthSubmodule_def, Submodule.mem_orthogonal]
  exact ⟨fun h x hx ↦ h x (Submodule.subset_span hx), fun h u hu ↦
    Submodule.span_induction (fun x hx ↦ h x hx) (inner_zero_left y)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hu⟩

lemma mem_orthSubmodule_iff_inner_right {s : Set E} {y : E} :
    y ∈ PointedCone.orthSubmodule s ↔ ∀ x ∈ s, ⟪y, x⟫_ℝ = 0 := by
  simp_rw [mem_orthSubmodule_iff, real_inner_comm]

theorem orthSubmodule_anti {s t : Set E} (h : s ⊆ t) :
    PointedCone.orthSubmodule t ≤ PointedCone.orthSubmodule s :=
  Submodule.orthogonal_le (Submodule.span_mono h)

/-- Intersection $K \cap v^\perp$ of a pointed cone `K` with the hyperplane orthogonal to `v`. -/
noncomputable def exposeBy (K : PointedCone ℝ E) (v : E) : PointedCone ℝ E :=
  K ⊓ PointedCone.ofSubmodule (ℝ ∙ v)ᗮ

lemma exposeBy_def (K : PointedCone ℝ E) (v : E) :
    K.exposeBy v = K ⊓ PointedCone.ofSubmodule (ℝ ∙ v)ᗮ := by rfl

@[simp, grind =] lemma mem_exposeBy_iff {K : PointedCone ℝ E} {v x : E} :
    x ∈ K.exposeBy v ↔ x ∈ K ∧ ⟪x, v⟫_ℝ = 0 := by
  rw [exposeBy_def, Submodule.mem_inf, mem_ofSubmodule_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

lemma mem_exposeBy_iff_inner_left {K : PointedCone ℝ E} {v x : E} :
    x ∈ K.exposeBy v ↔ x ∈ K ∧ ⟪v, x⟫_ℝ = 0 := by rw [mem_exposeBy_iff, real_inner_comm]

@[simp] lemma exposeBy_zero (K : PointedCone ℝ E) : K.exposeBy 0 = K := by ext x; simp

theorem exposeBy_le (K : PointedCone ℝ E) (v : E) : K.exposeBy v ≤ K := inf_le_left

theorem isFaceOf_exposeBy {K : PointedCone ℝ E} {v : E}
    (hv : v ∈ PointedCone.innerDual (K : Set E)) : (K.exposeBy v).IsFaceOf K := by
  refine IsFaceOf.of_mem_of_add_mem_left (K.exposeBy_le v) fun {x y} hx hy hxy ↦ ?_
  rw [mem_exposeBy_iff] at hxy ⊢
  have hsum : ⟪x, v⟫_ℝ + ⟪y, v⟫_ℝ = 0 := by rw [← inner_add_left, hxy.2]
  exact ⟨hx, by linarith [mem_innerDual_iff.mp hv hx, mem_innerDual_iff.mp hv hy]⟩

theorem exposeBy_eq_self_iff {K : PointedCone ℝ E} {v : E} :
    K.exposeBy v = K ↔ v ∈ PointedCone.orthSubmodule (K : Set E) := by
  rw [le_antisymm_iff, and_iff_right (K.exposeBy_le v), mem_orthSubmodule_iff]
  exact ⟨fun h x hx ↦ (mem_exposeBy_iff.mp (h hx)).2,
    fun h x hx ↦ mem_exposeBy_iff.mpr ⟨hx, h x hx⟩⟩

theorem exposeBy_lt_iff {K : PointedCone ℝ E} {v : E} :
    K.exposeBy v < K ↔ v ∉ PointedCone.orthSubmodule (K : Set E) := by
  rw [lt_iff_le_and_ne, and_iff_right (K.exposeBy_le v), ne_eq, exposeBy_eq_self_iff]

/-- `v` *exposes* `F` in `K` if `v ∈ PointedCone.innerDual K` and `K.exposeBy v = F`. -/
def Exposes (K F : PointedCone ℝ E) (v : E) : Prop :=
  v ∈ PointedCone.innerDual (K : Set E) ∧ K.exposeBy v = F

lemma exposes_def (K F : PointedCone ℝ E) (v : E) :
    K.Exposes F v = (v ∈ PointedCone.innerDual (K : Set E) ∧ K.exposeBy v = F) := by rfl

@[simp, grind =] lemma exposes_iff {K F : PointedCone ℝ E} {v : E} :
    K.Exposes F v ↔ v ∈ PointedCone.innerDual (K : Set E) ∧ K.exposeBy v = F := by rfl

theorem Exposes.isFaceOf {K F : PointedCone ℝ E} {v : E} (h : K.Exposes F v) : F.IsFaceOf K :=
  h.2 ▸ isFaceOf_exposeBy h.1

/-- A subcone `F` is an *exposed face* of `K` if some dual vector exposes `F` in `K`. -/
def IsExposedFaceOf (F K : PointedCone ℝ E) : Prop := ∃ v : E, K.Exposes F v

lemma isExposedFaceOf_def (F K : PointedCone ℝ E) :
    F.IsExposedFaceOf K = ∃ v : E, K.Exposes F v := by rfl

@[simp, grind =] lemma isExposedFaceOf_iff {F K : PointedCone ℝ E} :
    F.IsExposedFaceOf K ↔ ∃ v : E, K.Exposes F v := by rfl

theorem IsExposedFaceOf.isFaceOf {F K : PointedCone ℝ E}
    (h : F.IsExposedFaceOf K) : F.IsFaceOf K := let ⟨_, hv⟩ := h; hv.isFaceOf

theorem isExposedFaceOf_self (K : PointedCone ℝ E) : K.IsExposedFaceOf K := ⟨0, by simp⟩

/-- A pointed cone `K` is *facially exposed* if every face of `K` is an exposed face of `K`. -/
def IsFaciallyExposed (K : PointedCone ℝ E) : Prop :=
  ∀ ⦃F : PointedCone ℝ E⦄, F.IsFaceOf K → F.IsExposedFaceOf K

lemma isFaciallyExposed_def (K : PointedCone ℝ E) :
    K.IsFaciallyExposed = ∀ ⦃F : PointedCone ℝ E⦄, F.IsFaceOf K → F.IsExposedFaceOf K := by rfl

@[simp, grind =] lemma isFaciallyExposed_iff {K : PointedCone ℝ E} :
    K.IsFaciallyExposed ↔ ∀ ⦃F : PointedCone ℝ E⦄, F.IsFaceOf K → F.IsExposedFaceOf K := by rfl
end InnerDualAndExpose

section AdjointExpose
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem map_exposeBy_adjoint (K : PointedCone ℝ E) (M : E →ₗ[ℝ] F) (y : F) :
    (K.exposeBy (LinearMap.adjoint M y)).map M = (K.map M).exposeBy y := by
  ext z; simp only [mem_map, mem_exposeBy_iff, LinearMap.adjoint_inner_right]
  exact ⟨fun ⟨x, ⟨hx, h0⟩, hMx⟩ ↦ ⟨⟨x, hx, hMx⟩, hMx ▸ h0⟩,
    fun ⟨⟨x, hx, hMx⟩, h0⟩ ↦ ⟨x, ⟨hx, hMx.symm ▸ h0⟩, hMx⟩⟩

theorem mem_innerDual_exposeBy_map_iff (K : PointedCone ℝ E) (M : E →ₗ[ℝ] F) (y₁ y₂ : F) :
    y₂ ∈ PointedCone.innerDual (((K.map M).exposeBy y₁ : PointedCone ℝ F) : Set F) ↔
      LinearMap.adjoint M y₂ ∈ PointedCone.innerDual
        ((K.exposeBy (LinearMap.adjoint M y₁) : PointedCone ℝ E) : Set E) := by
  rw [← K.map_exposeBy_adjoint M y₁]; simp only [mem_innerDual_iff, SetLike.mem_coe, mem_map]
  exact ⟨fun h x hx ↦ by rw [LinearMap.adjoint_inner_right]; exact h ⟨x, hx, rfl⟩,
    fun h _ ⟨x, hx, hMx⟩ ↦ by rw [← hMx, ← LinearMap.adjoint_inner_right]; exact h hx⟩
end AdjointExpose
end PointedCone

namespace LinearEquiv
section FaciallyExposed
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma isFaciallyExposed_map_of_equiv (e : E ≃ₗ[ℝ] F) {K : PointedCone ℝ E}
    (hK : K.IsFaciallyExposed) : (K.map e.toLinearMap).IsFaciallyExposed := fun G hG ↦ by
  have hLG : (G.map e.symm.toLinearMap).map e.toLinearMap = G := by
    rw [PointedCone.map_map, e.comp_symm, PointedCone.map_id]
  obtain ⟨v, hv_dual, hv_exp⟩ :=
    hK ((PointedCone.isFaceOf_map_iff e.injective).mp (hLG.symm ▸ hG))
  let w : F := LinearMap.adjoint e.symm.toLinearMap v
  have hadj_w : LinearMap.adjoint e.toLinearMap w = v := ext_inner_left ℝ fun x ↦ by
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    simp only [LinearEquiv.coe_coe, e.symm_apply_apply]
  refine ⟨w, PointedCone.mem_innerDual_iff.mpr ?_, ?_⟩
  · rintro _ ⟨x, hxK, rfl⟩
    change 0 ≤ ⟪e.toLinearMap x, LinearMap.adjoint e.symm.toLinearMap v⟫_ℝ
    rw [LinearMap.adjoint_inner_right]; simpa using PointedCone.mem_innerDual_iff.mp hv_dual hxK
  · rw [← K.map_exposeBy_adjoint e.toLinearMap w, hadj_w, hv_exp, hLG]

/-- Facial exposedness is invariant under linear equivalences in finite dimensions. -/
theorem isFaciallyExposed_iff (e : E ≃ₗ[ℝ] F) {K : PointedCone ℝ E} :
    (K.map e.toLinearMap).IsFaciallyExposed ↔ K.IsFaciallyExposed :=
  ⟨fun h ↦ by
    simpa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] using
      isFaciallyExposed_map_of_equiv e.symm h, isFaciallyExposed_map_of_equiv e⟩
end FaciallyExposed
end LinearEquiv

namespace PointedCone
section MidpointAndMinimalFace
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem isFaceOf_iff_midpoint {F K : PointedCone ℝ E} :
    F.IsFaceOf K ↔
      F ≤ K ∧ ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → (1 / 2 : ℝ) • (x + y) ∈ F → x ∈ F ∧ y ∈ F := by
  refine ⟨fun hF ↦ ⟨hF.le, fun x y hx hy hmid ↦ ?_⟩, fun ⟨hle, hmid⟩ ↦
    IsFaceOf.of_mem_of_add_mem_left hle fun {x y} hx hy hxy ↦
      (hmid hx hy (Submodule.smul_mem F (⟨1 / 2, by norm_num⟩ : Nonneg ℝ) hxy)).1⟩
  have hsum : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F := by rwa [← smul_add]
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨hF.mem_of_smul_add_smul_mem_left hx hy hp hp hsum,
    hF.mem_of_smul_add_smul_mem_right hx hy hp hp hsum⟩

theorem exists_isFaceOf_coe_eq_iff_midpoint {K : PointedCone ℝ E} {S : Set E}
    (hne : S.Nonempty) (hconv : Convex ℝ S) (hSK : S ⊆ K) :
    (∀ x ∈ K, ∀ y ∈ K, (1 / 2 : ℝ) • (x + y) ∈ S → x ∈ S ∧ y ∈ S) ↔
      ∃ F : PointedCone ℝ E, F.IsFaceOf K ∧ (F : Set E) = S := by
  refine ⟨fun hmid ↦ ?_, fun ⟨F, hF, hFS⟩ ↦ by
    subst hFS; exact fun x hx y hy hm ↦ (isFaceOf_iff_midpoint.mp hF).2 hx hy hm⟩
  have htwo : ∀ x ∈ S, (0 : E) ∈ S ∧ (2 : ℝ) • x ∈ S := fun x hx ↦
    hmid 0 K.zero_mem ((2 : ℝ) • x) (Submodule.smul_mem K (⟨2, by norm_num⟩ : Nonneg ℝ) (hSK hx))
      (by simpa [zero_add, smul_smul] using hx)
  have hzero : (0 : E) ∈ S := let ⟨x₀, hx₀⟩ := hne; (htwo x₀ hx₀).1
  have hpow : ∀ (k : ℕ) {x : E}, x ∈ S → ((2 : ℝ) ^ k) • x ∈ S := fun k ↦ by
    induction k with
    | zero => intro _ hx; simpa using hx
    | succ _ ih => intro _ hx; simpa [smul_smul, pow_succ'] using (htwo _ (ih hx)).2
  have hsmul : ∀ {x : E}, x ∈ S → ∀ {c : ℝ}, 0 ≤ c → c • x ∈ S := fun {x} hx {c} hc ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge c
    have hk2 : c ≤ (2 : ℝ) ^ k := hk.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simpa [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ h2pos.ne'] using hconv hzero
      (hpow k hx) (sub_nonneg.mpr ((div_le_one h2pos).mpr hk2)) (div_nonneg hc h2pos.le) (by ring)
  have hadd : ∀ {x y : E}, x ∈ S → y ∈ S → x + y ∈ S := fun {x y} hx hy ↦ by
    simpa [smul_smul] using hconv (htwo x hx).2 (htwo y hy).2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by ring)
  exact ⟨PointedCone.ofConeComb S hne fun _ hx _ hy _ ha _ hb ↦ hadd (hsmul hx ha) (hsmul hy hb),
    isFaceOf_iff_midpoint.mpr ⟨hSK, fun x y hx hy hm ↦ hmid x hx y hy hm⟩, rfl⟩

theorem IsFaceOf.coe_eq_inter_span {F K : PointedCone ℝ E} (hF : F.IsFaceOf K) :
    (F : Set E) = (K : Set E) ∩ (Submodule.span ℝ (F : Set E) : Set E) := by
  ext y; refine ⟨fun hy ↦ ⟨hF.le hy, Submodule.subset_span hy⟩, fun ⟨hyK, hyspan⟩ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := PointedCone.mem_span.mp hyspan
  exact hF.mem_of_add_mem_left hyK (hF.le hv) (by simpa [sub_add_cancel] using hu)

theorem IsFaceOf.finrank_span_lt_of_lt [FiniteDimensional ℝ E] {F K : PointedCone ℝ E}
    (hF : F.IsFaceOf K) (hlt : F < K) :
    Module.finrank ℝ (Submodule.span ℝ (F : Set E)) <
      Module.finrank ℝ (Submodule.span ℝ (K : Set E)) :=
  Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne (Submodule.span_mono hF.le) fun heq ↦
    hlt.ne <| SetLike.ext' <| by
      rw [hF.coe_eq_inter_span, heq, Set.inter_eq_left.mpr Submodule.subset_span]

/-- The minimal face of `K` containing `S : Set E`. -/
def minimalFace (K : PointedCone ℝ E) (S : Set E) : PointedCone ℝ E :=
  K ⊓ sInf {F : PointedCone ℝ E | F.IsFaceOf K ∧ S ⊆ (F : Set E)}

lemma minimalFace_def (K : PointedCone ℝ E) (S : Set E) :
    K.minimalFace S = K ⊓ sInf {F : PointedCone ℝ E | F.IsFaceOf K ∧ S ⊆ (F : Set E)} := by rfl

theorem isFaceOf_minimalFace (K : PointedCone ℝ E) (S : Set E) :
    (K.minimalFace S).IsFaceOf K := IsFaceOf.sInf _ fun _ hf ↦ hf.1

theorem minimalFace_le_self (K : PointedCone ℝ E) (S : Set E) : K.minimalFace S ≤ K :=
  (K.isFaceOf_minimalFace S).le

theorem subset_minimalFace {K : PointedCone ℝ E} {S : Set E} (hS : S ⊆ K) :
    S ⊆ (K.minimalFace S : Set E) := fun _ hx ↦
  Submodule.mem_inf.mpr ⟨hS hx, Submodule.mem_sInf.mpr fun _ hF ↦ hF.2 hx⟩

theorem minimalFace_le {K F : PointedCone ℝ E} {S : Set E} (hF : F.IsFaceOf K) (hS : S ⊆ F) :
    K.minimalFace S ≤ F := inf_le_of_right_le (sInf_le ⟨hF, hS⟩)

theorem minimalFace_mono {K : PointedCone ℝ E} {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) :
    K.minimalFace S₁ ≤ K.minimalFace S₂ :=
  inf_le_inf_left K (sInf_le_sInf fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩)
end MidpointAndMinimalFace

theorem finrank_span_exposeBy_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : PointedCone ℝ E} {v : E}
    (hv : v ∉ PointedCone.orthSubmodule (K : Set E)) :
    Module.finrank ℝ (Submodule.span ℝ (K.exposeBy v : Set E)) <
      Module.finrank ℝ (Submodule.span ℝ (K : Set E)) :=
  Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne (Submodule.span_mono (K.exposeBy_le v))
    fun heq ↦ hv <| mem_orthSubmodule_iff.mpr fun _ hx ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp <|
        (Submodule.span_le.mpr fun _ hz ↦
          Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (mem_exposeBy_iff.mp hz).2)
        (heq ▸ Submodule.subset_span hx)
end PointedCone

namespace Convex
section IntrinsicInterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma mem_openSegment_of_one_lt {x y : E} {α : ℝ} (hα : 1 < α) :
    x ∈ openSegment ℝ y (α • x + (1 - α) • y) := by
  have hαpos : 0 < α := by linarith
  refine ⟨1 - α⁻¹, α⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hα), inv_pos.mpr hαpos, by ring, ?_⟩
  have hcoef : (1 - α⁻¹) + α⁻¹ * (1 - α) = 0 := by field_simp; ring
  calc (1 - α⁻¹) • y + α⁻¹ • (α • x + (1 - α) • y)
    _ = (α⁻¹ * α) • x + ((1 - α⁻¹) + α⁻¹ * (1 - α)) • y := by module
    _ = x := by rw [inv_mul_cancel₀ hαpos.ne', one_smul, hcoef, zero_smul, add_zero]

/-- **Rockafellar's segment-extension theorem** for `intrinsicInterior ℝ C` in finite dims. -/
theorem mem_intrinsicInterior_iff {C : Set E} (hC : Convex ℝ C) {x : E} :
    x ∈ intrinsicInterior ℝ C ↔
      x ∈ C ∧ ∀ y ∈ C, ∃ α : ℝ, 1 < α ∧ α • x + (1 - α) • y ∈ C := by
  refine ⟨fun hx ↦ ⟨intrinsicInterior_subset hx, fun y hy ↦ ?_⟩, fun ⟨hxC, hext⟩ ↦ ?_⟩
  · obtain ⟨xA, hxA, rfl⟩ := mem_intrinsicInterior.mp hx
    let _ : Nonempty (affineSpan ℝ C) := ⟨xA⟩
    let d : (affineSpan ℝ C).direction := xA -ᵥ ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxA)
    have hd1 : 0 < ‖d‖ + 1 := by positivity
    let ε : ℝ := r / (‖d‖ + 1)
    have hmem : ε • d +ᵥ xA ∈ Metric.ball xA r := by
      rw [Metric.mem_ball, dist_vadd_left, norm_smul, Real.norm_of_nonneg (div_pos hr hd1).le]
      calc r / (‖d‖ + 1) * ‖d‖ = r * (‖d‖ / (‖d‖ + 1)) := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one hd1).mpr (by linarith)) hr
        _ = r := mul_one r
    have hcast : ((ε • d +ᵥ xA : affineSpan ℝ C) : E) =
        (1 + ε) • (xA : E) + (1 - (1 + ε)) • y := by
      change (ε : ℝ) • ((xA : E) - y) + (xA : E) = (1 + ε) • (xA : E) + (1 - (1 + ε)) • y; module
    exact ⟨1 + ε, by linarith [div_pos hr hd1], hcast ▸ hball hmem⟩
  · obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior hC ⟨x, hxC⟩
    obtain ⟨α, hα, hzC⟩ := hext y (intrinsicInterior_subset hy)
    exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hy (subset_intrinsicClosure hzC) (mem_openSegment_of_one_lt hα)

/-- Relative interior commutes with nonempty finite intersections of convex sets. -/
theorem intrinsicInterior_iInter {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, Convex ℝ (C i)) (hne : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, C i) = ⋂ i, intrinsicInterior ℝ (C i) := by
  let _ := Fintype.ofFinite ι
  have hCi : Convex ℝ (⋂ i, C i) := convex_iInter hC
  ext x; simp only [Set.mem_iInter]; refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨α, hα, hz⟩ := (hCi.mem_intrinsicInterior_iff.mp hx).2 x₀
      (Set.mem_iInter.mpr fun j ↦ intrinsicInterior_subset (Set.mem_iInter.mp hx₀ j))
    exact (hC i).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (Set.mem_iInter.mp hx₀ i) (subset_intrinsicClosure (Set.mem_iInter.mp hz i))
      (mem_openSegment_of_one_lt hα)
  · refine hCi.mem_intrinsicInterior_iff.mpr
      ⟨Set.mem_iInter.mpr fun i ↦ intrinsicInterior_subset (hx i), fun y hy ↦ ?_⟩
    rcases isEmpty_or_nonempty ι with hE | _
    · exact ⟨2, by norm_num, Set.mem_iInter.mpr fun i ↦ hE.elim i⟩
    · choose α hα1 hαmem using fun i ↦
        ((hC i).mem_intrinsicInterior_iff.mp (hx i)).2 y (Set.mem_iInter.mp hy i)
      let β : ℝ := Finset.univ.inf' Finset.univ_nonempty α
      have hβ1 : 1 < β := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα1 i
      refine ⟨β, hβ1, Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hβle : β ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
      have hden : 0 < α i - 1 := sub_pos.mpr (hα1 i)
      let s : ℝ := (β - 1) / (α i - 1)
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hβ1.le) hden.le
      have hcomb := (hC i) (intrinsicInterior_subset (hx i)) (hαmem i) hs1 hs0 (by ring)
      have hs_mul : s * (α i - 1) = β - 1 := div_mul_cancel₀ (β - 1) hden.ne'
      have heq : (1 - s) • x + s • (α i • x + (1 - α i) • y) = β • x + (1 - β) • y := calc
        (1 - s) • x + s • (α i • x + (1 - α i) • y)
          = (1 + s * (α i - 1)) • x + (-(s * (α i - 1))) • y := by module
        _ = β • x + (1 - β) • y := by rw [hs_mul]; module
      rwa [← heq]
end IntrinsicInterior
end Convex

namespace LinearMap
/-- Relative interior commutes with linear images of convex sets in finite dimensions. -/
theorem intrinsicInterior_image_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (M : E →ₗ[ℝ] F) {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (M '' C) = M '' intrinsicInterior ℝ C := by
  have hMC : Convex ℝ (M '' C) := hC.linear_image M
  ext b; refine ⟨fun hb ↦ ?_, ?_⟩
  · obtain ⟨⟨x₀, hx₀, rfl⟩, hb_ext⟩ := hMC.mem_intrinsicInterior_iff.mp hb
    have hCb : Convex ℝ (C ∩ M ⁻¹' {M x₀}) :=
      hC.inter ((convex_singleton (M x₀)).linear_preimage M)
    obtain ⟨x, hx_ri⟩ := Set.Nonempty.intrinsicInterior hCb ⟨x₀, hx₀, rfl⟩
    have hxCb := intrinsicInterior_subset hx_ri
    refine ⟨x, hC.mem_intrinsicInterior_iff.mpr ⟨hxCb.1, fun y hy ↦ ?_⟩, hxCb.2⟩
    obtain ⟨α₁, hα₁, z, hzC, hzM⟩ := hb_ext (M y) ⟨y, hy, rfl⟩
    have hα₁pos : 0 < α₁ := by linarith
    let t : ℝ := α₁⁻¹; have ht0 : 0 < t := inv_pos.mpr hα₁pos
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hα₁
    let u : E := t • z + (1 - t) • y
    have huM : M u = M x₀ := by
      simp only [u, map_add, map_smul, hzM, smul_add, smul_smul, t]
      have h2 : α₁⁻¹ * (1 - α₁) + (1 - α₁⁻¹) = 0 := by field_simp; ring
      calc (α₁⁻¹ * α₁) • M x₀ + (α₁⁻¹ * (1 - α₁)) • M y + (1 - α₁⁻¹) • M y
        _ = (α₁⁻¹ * α₁) • M x₀ + (α₁⁻¹ * (1 - α₁) + (1 - α₁⁻¹)) • M y := by module
        _ = M x₀ := by rw [inv_mul_cancel₀ hα₁pos.ne', one_smul, h2, zero_smul, add_zero]
    obtain ⟨α₂, hα₂, hwCb⟩ := (hCb.mem_intrinsicInterior_iff.mp hx_ri).2 u
      ⟨hC hzC hy ht0.le (sub_nonneg.mpr ht1.le) (by ring), huM⟩
    let D : ℝ := 1 + (α₂ - 1) * t
    have hDpos : 0 < D := by linarith [mul_pos (sub_pos.mpr hα₂) ht0]
    let s : ℝ := ((α₂ - 1) * t) / D
    have h1s : 1 - s = D⁻¹ := by simp only [s, D]; field_simp; ring
    have hcomb := hC hwCb.1 hzC (h1s ▸ inv_nonneg.mpr hDpos.le)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hα₂.le) ht0.le) hDpos.le) (by ring)
    have h1αD : 1 - α₂ / D = ((1 - α₂) * (1 - t)) * D⁻¹ := by simp only [D]; field_simp; ring
    have heq : (1 - s) • (α₂ • x + (1 - α₂) • u) + s • z = (α₂ / D) • x + (1 - α₂ / D) • y := by
      rw [h1αD, div_eq_mul_inv α₂ D, h1s, show s = ((α₂ - 1) * t) * D⁻¹ from div_eq_mul_inv _ _]
      simp only [u]; module
    exact ⟨α₂ / D, (one_lt_div hDpos).mpr
      (by linarith [mul_lt_mul_of_pos_left ht1 (sub_pos.mpr hα₂)]), heq ▸ hcomb⟩
  · rintro ⟨x, hx, rfl⟩; obtain ⟨hxC, hx_ext⟩ := hC.mem_intrinsicInterior_iff.mp hx
    refine hMC.mem_intrinsicInterior_iff.mpr ⟨⟨x, hxC, rfl⟩, ?_⟩
    rintro _ ⟨y, hyC, rfl⟩; obtain ⟨α, hα, hz⟩ := hx_ext y hyC
    exact ⟨α, hα, α • x + (1 - α) • y, hz, by simp [map_add, map_smul]⟩
end LinearMap

namespace PointedCone
section BorweinWolkowicz
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem inter_orthogonal_singleton_subset_of_mem_intrinsicInterior
    {S₁ S₂ T : Set E} {dBar d : E} (hS : S₁ ⊆ S₂)
    (hdBar : dBar ∈ intrinsicInterior ℝ
      ((PointedCone.innerDual S₁ : Set E) ∩ (PointedCone.orthSubmodule T : Set E)))
    (hd : d ∈ (PointedCone.innerDual S₂ : Set E) ∩ (PointedCone.orthSubmodule T : Set E)) :
    S₁ ∩ ((ℝ ∙ dBar)ᗮ : Set E) ⊆ S₂ ∩ ((ℝ ∙ d)ᗮ : Set E) := by
  have hD := (PointedCone.innerDual S₁).convex.inter (PointedCone.orthSubmodule T).convex
  obtain ⟨α, hα, hw⟩ :=
    (hD.mem_intrinsicInterior_iff.mp hdBar).2 d ⟨PointedCone.innerDual_anti hS hd.1, hd.2⟩
  rintro x ⟨hx₁, hx_orth⟩
  have hxw : 0 ≤ ⟪x, α • dBar + (1 - α) • d⟫_ℝ := mem_innerDual_iff.mp hw.1 hx₁
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx_orth, mul_zero, zero_add] at hxw
  exact ⟨hS hx₁, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (by nlinarith [mem_innerDual_iff.mp hd.1 (hS hx₁)])⟩

theorem le_exposeBy_of_mem_intrinsicInterior {F K : PointedCone ℝ E} {x v : E}
    (hFK : F ≤ K) (hx : x ∈ intrinsicInterior ℝ (F : Set E))
    (hv : v ∈ PointedCone.innerDual (K : Set E)) (hxv : ⟪x, v⟫_ℝ = 0) : F ≤ K.exposeBy v := by
  intro y hy; obtain ⟨α, hα, hzF⟩ := (F.convex.mem_intrinsicInterior_iff.mp hx).2 y hy
  have hzv : 0 ≤ ⟪α • x + (1 - α) • y, v⟫_ℝ := mem_innerDual_iff.mp hv (hFK hzF)
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    hxv, mul_zero, zero_add] at hzv
  exact mem_exposeBy_iff.mpr ⟨hFK hy, by nlinarith [mem_innerDual_iff.mp hv (hFK hy)]⟩

private lemma exists_mem_innerDual_notMem_orthSubmodule_of_notMem_intrinsicInterior
    {K : PointedCone ℝ E} {x : E} (hxK : x ∈ K) (hx_not : x ∉ intrinsicInterior ℝ (K : Set E)) :
    ∃ v ∈ PointedCone.innerDual (K : Set E),
      v ∉ PointedCone.orthSubmodule (K : Set E) ∧ ⟪x, v⟫_ℝ = 0 := by
  let W : Submodule ℝ E := Submodule.span ℝ (K : Set E)
  let U : Set W := ((↑) : W → E) ⁻¹' (K : Set E)
  have hU_conv : Convex ℝ U := K.convex.linear_preimage W.subtype
  have h0U : (0 : W) ∈ U := K.zero_mem
  have hU_aff : affineSpan ℝ U = ⊤ := by
    have hU_span : Submodule.span ℝ U = ⊤ := eq_top_iff.mpr fun ⟨w, hw⟩ _ ↦ by
      obtain ⟨p, hp, n, hn, rfl⟩ := PointedCone.mem_span.mp hw
      exact sub_mem (Submodule.subset_span (show (⟨p, Submodule.subset_span hp⟩ : W) ∈ U from hp))
        (Submodule.subset_span (show (⟨n, Submodule.subset_span hn⟩ : W) ∈ U from hn))
    refine eq_top_iff.mpr fun w _ ↦ ?_
    have hw_dir : w ∈ (affineSpan ℝ U).direction := direction_affineSpan ℝ U ▸
      (Submodule.span_le.mpr fun u hu ↦ by simpa using vsub_mem_vectorSpan ℝ hu h0U)
        (hU_span ▸ Submodule.mem_top)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hw_dir (subset_affineSpan ℝ U h0U)
  let xW : W := ⟨x, Submodule.subset_span hxK⟩
  have hxW_not : xW ∉ interior U := fun hxW_int ↦ hx_not <| K.convex.mem_intrinsicInterior_iff.mpr
    ⟨hxK, fun y hyK ↦
      let ⟨α, hα, hzU⟩ := (hU_conv.mem_intrinsicInterior_iff.mp
        (interior_subset_intrinsicInterior hxW_int)).2 ⟨y, Submodule.subset_span hyK⟩ hyK
      ⟨α, hα, hzU⟩⟩
  obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hU_conv hxW_not
    (hU_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hU_aff)
  let g : StrongDual ℝ W := -f
  have hg_ge : ∀ u ∈ U, g xW ≤ g u := fun u hu ↦ neg_le_neg (hf_le u hu)
  have hgx_zero : g xW = 0 := by
    have h2 := hg_ge ((2 : ℝ) • xW) (Submodule.smul_mem K (⟨2, by norm_num⟩ : Nonneg ℝ) hxK)
    rw [map_smul, smul_eq_mul] at h2; linarith [show g xW ≤ 0 by simpa using hg_ge 0 h0U]
  have := FiniteDimensional.completeSpace ℝ W
  let w₀ : W := (InnerProductSpace.toDual ℝ W).symm g
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ (neg_ne_zero.mpr hf_ne)
    ((InnerProductSpace.toDual ℝ W).symm.map_eq_zero_iff.mp h0)
  refine ⟨(w₀ : E), mem_innerDual_iff.mpr fun y hyK ↦ ?_, fun hv_orth ↦ hw₀_ne <| Subtype.ext <|
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal w₀.2 hv_orth), ?_⟩
  · have hp : ⟪w₀, (⟨y, Submodule.subset_span hyK⟩ : W)⟫_ℝ = g ⟨y, Submodule.subset_span hyK⟩ :=
      InnerProductSpace.toDual_symm_apply
    rw [real_inner_comm]; exact hp.symm ▸ (hgx_zero ▸ hg_ge _ hyK)
  · rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply.trans hgx_zero

omit [FiniteDimensional ℝ E] in
private lemma mem_face_of_ext {F K : PointedCone ℝ E} (hF : F.IsFaceOf K) {x y : E} {α : ℝ}
    (hxF : x ∈ F) (hyK : y ∈ K) (hα : 1 < α) (hzK : α • x + (1 - α) • y ∈ K) : y ∈ F := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsum : (α • x + (1 - α) • y) + (α - 1) • y ∈ F := by
    rw [show (α • x + (1 - α) • y) + (α - 1) • y = α • x by module]
    exact Submodule.smul_mem F ⟨α, by linarith⟩ hxF
  exact (F.smul_mem_iff hα1).mp
    (hF.mem_of_add_mem_right hzK (Submodule.smul_mem K ⟨α - 1, hα1.le⟩ hyK) hsum)

private lemma notMem_intrinsicInterior_of_isFaceOf_lt {F K : PointedCone ℝ E}
    (hF : F.IsFaceOf K) (hlt : F < K) {x : E} (hxF : x ∈ F) :
    x ∉ intrinsicInterior ℝ (K : Set E) := fun hx_riK ↦ hlt.not_ge fun y hyK ↦
  let ⟨_, hα, hzK⟩ := (K.convex.mem_intrinsicInterior_iff.mp hx_riK).2 y hyK
  mem_face_of_ext hF hxF hyK hα hzK

theorem IsFaceOf.exists_mem_innerDual_exposeBy_ge {F K : PointedCone ℝ E}
    (hF : F.IsFaceOf K) (hlt : F < K) :
    ∃ v ∈ PointedCone.innerDual (K : Set E),
      v ∉ PointedCone.orthSubmodule (K : Set E) ∧ F ≤ K.exposeBy v := by
  obtain ⟨x, hx_riF⟩ := Set.Nonempty.intrinsicInterior F.convex ⟨0, F.zero_mem⟩
  have hxF : x ∈ F := intrinsicInterior_subset hx_riF
  obtain ⟨v, hv_dual, hv_not_orth, hxv⟩ :=
    exists_mem_innerDual_notMem_orthSubmodule_of_notMem_intrinsicInterior (hF.le hxF)
      (notMem_intrinsicInterior_of_isFaceOf_lt hF hlt hxF)
  exact ⟨v, hv_dual, hv_not_orth, le_exposeBy_of_mem_intrinsicInterior hF.le hx_riF hv_dual hxv⟩

/-- **Borwein–Wolkowicz proper exposed face theorem**: every proper face `F < K` in finite
dimensions is a face of a proper exposed face `L < K`. -/
theorem IsFaceOf.exists_isExposedFaceOf_lt {F K : PointedCone ℝ E}
    (hF : F.IsFaceOf K) (hlt : F < K) :
    ∃ L : PointedCone ℝ E, L.IsExposedFaceOf K ∧ L < K ∧ F.IsFaceOf L :=
  let ⟨v, hv_dual, hv_not_orth, hFL⟩ := hF.exists_mem_innerDual_exposeBy_ge hlt
  ⟨K.exposeBy v, ⟨v, hv_dual, rfl⟩, exposeBy_lt_iff.mpr hv_not_orth,
    (hF.isFaceOf_iff_le (isFaceOf_exposeBy hv_dual)).mpr hFL⟩

theorem minimalFace_singleton_eq_iff_mem_intrinsicInterior {F K : PointedCone ℝ E} {b : E}
    (hF : F.IsFaceOf K) (hb : b ∈ F) :
    K.minimalFace {b} = F ↔ b ∈ intrinsicInterior ℝ (F : Set E) := by
  have hMF_le : K.minimalFace {b} ≤ F := K.minimalFace_le hF (Set.singleton_subset_iff.mpr hb)
  have hb_MF : b ∈ K.minimalFace {b} :=
    K.subset_minimalFace (Set.singleton_subset_iff.mpr (hF.le hb)) rfl
  refine ⟨fun heq ↦ by_contra fun hb_not_ri ↦ ?_, fun hb_ri ↦ le_antisymm hMF_le fun y hyF ↦ ?_⟩
  · obtain ⟨v, hv_dual, hv_not_orth, hbv⟩ :=
      exists_mem_innerDual_notMem_orthSubmodule_of_notMem_intrinsicInterior hb hb_not_ri
    have hle := K.minimalFace_le ((isFaceOf_exposeBy hv_dual).trans hF)
      (Set.singleton_subset_iff.mpr (mem_exposeBy_iff.mpr ⟨hb, hbv⟩))
    exact (exposeBy_lt_iff.mpr hv_not_orth).not_ge (heq ▸ hle)
  · by_contra hy_not
    exact notMem_intrinsicInterior_of_isFaceOf_lt
      (((K.isFaceOf_minimalFace {b}).isFaceOf_iff_le hF).mpr hMF_le)
      (lt_of_le_of_ne hMF_le fun h ↦ hy_not (h ▸ hyF)) hb_MF hb_ri

/-- Convex-set minimal-face characterization via `intrinsicInterior`. -/
theorem minimalFace_eq_iff_inter_intrinsicInterior_nonempty {F K : PointedCone ℝ E} {S : Set E}
    (hF : F.IsFaceOf K) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) (hSF : S ⊆ F) :
    K.minimalFace S = F ↔ (S ∩ intrinsicInterior ℝ (F : Set E)).Nonempty := by
  obtain ⟨x, hx_riS⟩ := Set.Nonempty.intrinsicInterior hS_conv hS_ne
  have hxS : x ∈ S := intrinsicInterior_subset hx_riS
  have hMS_eq_Mx : K.minimalFace S = K.minimalFace {x} := le_antisymm
    (K.minimalFace_le (K.isFaceOf_minimalFace {x}) fun y hyS ↦
      let ⟨_, hα, hzS⟩ := (hS_conv.mem_intrinsicInterior_iff.mp hx_riS).2 y hyS
      mem_face_of_ext (K.isFaceOf_minimalFace {x})
        (K.subset_minimalFace (Set.singleton_subset_iff.mpr (hF.le (hSF hxS))) rfl)
        (hF.le (hSF hyS)) hα (hF.le (hSF hzS)))
    (K.minimalFace_mono (Set.singleton_subset_iff.mpr hxS))
  refine ⟨fun heq ↦ ⟨x, hxS,
      (minimalFace_singleton_eq_iff_mem_intrinsicInterior hF (hSF hxS)).mp (hMS_eq_Mx ▸ heq)⟩,
    fun ⟨z, hzS, hz_riF⟩ ↦ le_antisymm (K.minimalFace_le hF hSF) <|
      (minimalFace_singleton_eq_iff_mem_intrinsicInterior hF (hSF hzS)).mpr hz_riF ▸
        K.minimalFace_mono (Set.singleton_subset_iff.mpr hzS)⟩

/-- **Conic theorem of the alternative** between strict primal feasibility and dual exposure. -/
theorem strictFeasible_xor_exists_exposing (K : PointedCone ℝ E) (M : E →ₗ[ℝ] F) {b : F}
    (hb : b ∈ K.map M) :
    Xor (∃ x ∈ intrinsicInterior ℝ (K : Set E), M x = b)
      (∃ v : F, LinearMap.adjoint M v ∈ PointedCone.innerDual (K : Set E) ∧
        LinearMap.adjoint M v ∉ PointedCone.orthSubmodule (K : Set E) ∧ ⟪v, b⟫_ℝ = 0) := by
  have hstrict_iff : (∃ x ∈ intrinsicInterior ℝ (K : Set E), M x = b) ↔
      b ∈ intrinsicInterior ℝ (K.map M : Set F) := by
    rw [PointedCone.coe_map, LinearMap.intrinsicInterior_image_eq M K.convex, Set.mem_image]
  have hdual_iff : ∀ v : F,
      (LinearMap.adjoint M v ∈ PointedCone.innerDual (K : Set E) ∧
          LinearMap.adjoint M v ∉ PointedCone.orthSubmodule (K : Set E) ∧ ⟪v, b⟫_ℝ = 0) ↔
        (v ∈ PointedCone.innerDual (K.map M : Set F) ∧
          v ∉ PointedCone.orthSubmodule (K.map M : Set F) ∧ ⟪b, v⟫_ℝ = 0) := fun v ↦ by
    simp [mem_innerDual_iff, mem_orthSubmodule_iff, PointedCone.coe_map,
      LinearMap.adjoint_inner_right, real_inner_comm]
  by_cases hP : ∃ x ∈ intrinsicInterior ℝ (K : Set E), M x = b
  · refine Or.inl ⟨hP, fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨hv1, hv2, hv3⟩ := (hdual_iff v).mp hv
    exact hv2 (exposeBy_eq_self_iff.mp (le_antisymm (exposeBy_le _ _)
      (le_exposeBy_of_mem_intrinsicInterior le_rfl (hstrict_iff.mp hP) hv1 hv3)))
  · obtain ⟨v, hv1, hv2, hv3⟩ :=
      exists_mem_innerDual_notMem_orthSubmodule_of_notMem_intrinsicInterior hb
        (mt hstrict_iff.mpr hP)
    exact Or.inr ⟨⟨v, (hdual_iff v).mpr ⟨hv1, hv2, hv3⟩⟩, hP⟩
end BorweinWolkowicz
end PointedCone

namespace ProperCone
/-- The nonnegative orthant `ProperCone.nonnegOrthant n` is facially exposed. -/
theorem isFaciallyExposed_nonnegOrthant (n : Type*) [Fintype n] :
    ((ProperCone.nonnegOrthant n : PointedCone ℝ (EuclideanSpace ℝ n))).IsFaciallyExposed := by
  classical
  let K : PointedCone ℝ (EuclideanSpace ℝ n) := ProperCone.nonnegOrthant n
  intro F hF; obtain ⟨x, hx_ri⟩ := Set.Nonempty.intrinsicInterior F.convex ⟨0, F.zero_mem⟩
  have hxF : x ∈ F := intrinsicInterior_subset hx_ri
  have hxK : ∀ i, 0 ≤ x.ofLp i := mem_nonnegOrthant_iff.mp (hF.le hxF)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ if x.ofLp i = 0 then (1 : ℝ) else 0
  have hv_dual : v ∈ PointedCone.innerDual (K : Set (EuclideanSpace ℝ n)) :=
    PointedCone.mem_innerDual_iff.mpr fun y hy ↦ by
      rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [v, RCLike.inner_apply, conj_trivial]; split_ifs <;>
        nlinarith [mem_nonnegOrthant_iff.mp hy i]
  have hxv : ⟪x, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [v, RCLike.inner_apply, conj_trivial]; split_ifs with h0 <;> simp [h0]
  refine ⟨v, hv_dual, le_antisymm (fun y hy ↦ ?_)
    (PointedCone.le_exposeBy_of_mem_intrinsicInterior hF.le hx_ri hv_dual hxv)⟩
  obtain ⟨hyK_mem, hyv⟩ := PointedCone.mem_exposeBy_iff.mp hy
  have hyK : ∀ i, 0 ≤ y.ofLp i := mem_nonnegOrthant_iff.mp hyK_mem
  have hy_zero : ∀ i, x.ofLp i = 0 → y.ofLp i = 0 := fun i hxi ↦ by
    rw [PiLp.inner_apply] at hyv
    simpa [v, hxi] using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      simp only [v, RCLike.inner_apply, conj_trivial]; split_ifs <;> nlinarith [hyK j]).mp
        hyv i (Finset.mem_univ i)
  let M : ℝ := (∑ j : n, y.ofLp j / x.ofLp j) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (hyK j) (hxK j)) zero_lt_one
  have hzK : (2 : ℝ) • x - M⁻¹ • y ∈ K := mem_nonnegOrthant_iff.mpr fun i ↦ by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (hxK i) with hxi0 | hxi_pos
    · rw [← hxi0, hy_zero i hxi0.symm]; linarith
    · linarith [(inv_mul_le_iff₀ hM_pos).mpr ((div_le_iff₀ hxi_pos).mp <|
        (Finset.single_le_sum (fun j _ ↦ div_nonneg (hyK j) (hxK j)) (Finset.mem_univ i)).trans
          (by dsimp only [M]; linarith))]
  exact (F.smul_mem_iff (inv_pos.mpr hM_pos)).mp (hF.mem_of_add_mem_left
    (Submodule.smul_mem K ⟨M⁻¹, inv_nonneg.mpr hM_pos.le⟩ hyK_mem) hzK
    (by rw [add_sub_cancel]; exact Submodule.smul_mem F ⟨2, by norm_num⟩ hxF))

private lemma symm_psd_ker_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →ₗ[ℝ] H} (hsym : ∀ u v : H, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ)
    (hpsd : ∀ u : H, 0 ≤ ⟪u, T u⟫_ℝ) {z : H} (hz : ⟪z, T z⟫_ℝ = 0) : T z = 0 := by
  let w : H := T z; let a : ℝ := ⟪w, T w⟫_ℝ; let b : ℝ := ⟪w, w⟫_ℝ
  have hu : 0 ≤ ⟪(a + 1) • z - b • w, T ((a + 1) • z - b • w)⟫_ℝ := hpsd _
  have hzw : ⟪z, T w⟫_ℝ = b := hsym z w; have hwz : ⟪w, T z⟫_ℝ = b := rfl
  rw [map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_smul_right, RCLike.conj_to_real,
    RCLike.conj_to_real, hz, hzw, hwz] at hu
  change 0 ≤ (a + 1) * ((a + 1) * 0) - (a + 1) * (b * b) - (b * ((a + 1) * b) - b * (b * a)) at hu
  exact inner_self_eq_zero.mp (by nlinarith [hpsd w, real_inner_self_nonneg (x := w)] : b = 0)

private lemma exists_coercive_on_ker_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H →ₗ[ℝ] H}
    (hsym : ∀ u v : H, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) (hpsd : ∀ u : H, 0 ≤ ⟪u, T u⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ^ 2 ≤ ⟪z, T z⟫_ℝ := by
  let W : Submodule ℝ H := LinearMap.ker T; let S : Set Wᗮ := Metric.sphere (0 : Wᗮ) 1
  have hmem_S : ∀ {z : H} (hz : z ∈ Wᗮ), z ≠ 0 → (⟨‖z‖⁻¹ • z, Wᗮ.smul_mem _ hz⟩ : Wᗮ) ∈ S :=
    fun {z} _ hzne ↦ by
      rw [Metric.mem_sphere, dist_zero_right]; change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    by_cases hzne : z = 0; · simp [hzne]
    exact (Set.eq_empty_iff_forall_notMem.mp hS_empty _ (hmem_S hz hzne)).elim
  · let φ : Wᗮ → ℝ := fun z ↦ ⟪(z : H), T (z : H)⟫_ℝ
    have hφ : Continuous φ :=
      continuous_subtype_val.inner (T.continuous_of_finiteDimensional.comp continuous_subtype_val)
    obtain ⟨z₀, hz₀S, hz₀_min⟩ :=
      (isCompact_sphere (0 : Wᗮ) 1).exists_isMinOn hS_ne hφ.continuousOn
    have hz₀_ne : (z₀ : H) ≠ 0 := fun h0 ↦ by simp [h0] at hz₀S
    refine ⟨φ z₀, lt_of_le_of_ne (hpsd z₀) fun h0 ↦ hz₀_ne <| (inner_self_eq_zero (𝕜 := ℝ)).mp <|
      Submodule.inner_right_of_mem_orthogonal (symm_psd_ker_of_inner_eq_zero hsym hpsd h0.symm)
        z₀.2, fun z hz ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hzne; · simp
    have hmin : φ z₀ ≤ φ ⟨‖z‖⁻¹ • z, Wᗮ.smul_mem _ hz⟩ := hz₀_min (hmem_S hz hzne)
    dsimp only [φ, Submodule.coe_mk] at hmin
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hmin
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
    have hinv : ‖z‖⁻¹ * (‖z‖⁻¹ * ⟪z, T z⟫_ℝ) * ‖z‖ ^ 2 = ⟪z, T z⟫_ℝ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖z‖)]

/-- The positive semidefinite cone `ProperCone.psdCone n` is facially exposed. -/
theorem isFaciallyExposed_psdCone (n : Type*) [Fintype n] :
    ((ProperCone.psdCone n : PointedCone ℝ (Matrix.SymmFrobenius n))).IsFaciallyExposed := by
  classical
  let K : PointedCone ℝ (Matrix.SymmFrobenius n) := ProperCone.psdCone n
  intro F hF; obtain ⟨X, hX_ri⟩ := Set.Nonempty.intrinsicInterior F.convex ⟨0, F.zero_mem⟩
  have hXF : X ∈ F := intrinsicInterior_subset hX_ri
  let TX : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := Matrix.toEuclideanLin X.toMatrix
  have hsym_mat : ∀ (Z : Matrix.SymmFrobenius n) (u v : EuclideanSpace ℝ n),
      ⟪u, Matrix.toEuclideanLin Z.toMatrix v⟫_ℝ = ⟪Matrix.toEuclideanLin Z.toMatrix u, v⟫_ℝ :=
    fun Z u v ↦ by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Z.conjTranspose_toMatrix]
  have hpsd_lin : ∀ {Z : Matrix.SymmFrobenius n}, Z ∈ ProperCone.psdCone n →
      ∀ u, 0 ≤ ⟪u, Matrix.toEuclideanLin Z.toMatrix u⟫_ℝ := fun hZ u ↦ by
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
    exact inner_nonneg_of_mem_psdCone (outerSelf_mem_psdCone u) hZ
  let W : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker TX; let b := stdOrthonormalBasis ℝ W
  let P : Matrix.SymmFrobenius n := ∑ i, Matrix.SymmFrobenius.outerSelf (b i : EuclideanSpace ℝ n)
  have hP_dual : P ∈ PointedCone.innerDual (K : Set (Matrix.SymmFrobenius n)) :=
    PointedCone.mem_innerDual_iff.mpr fun Z hZ ↦ inner_nonneg_of_mem_psdCone hZ
      (Submodule.sum_mem _ fun i _ ↦ outerSelf_mem_psdCone (b i : EuclideanSpace ℝ n))
  have hXP : ⟪X, P⟫_ℝ = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_comm, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
    have hbi : TX (b i : EuclideanSpace ℝ n) = 0 := (b i).2; rw [hbi, inner_zero_right]
  refine ⟨P, hP_dual, le_antisymm (fun Y hY ↦ ?_)
    (PointedCone.le_exposeBy_of_mem_intrinsicInterior hF.le hX_ri hP_dual hXP)⟩
  obtain ⟨hYK, hYP⟩ := PointedCone.mem_exposeBy_iff.mp hY
  let TY : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := Matrix.toEuclideanLin Y.toMatrix
  have hW_le_kerY : W ≤ LinearMap.ker TY := fun w hw ↦ by
    rw [inner_sum] at hYP
    have hbi_ker : ∀ i, TY (b i : EuclideanSpace ℝ n) = 0 := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        inner_nonneg_of_mem_psdCone hYK (outerSelf_mem_psdCone _)).mp hYP i (Finset.mem_univ i)
      rw [real_inner_comm, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin] at hi0
      exact symm_psd_ker_of_inner_eq_zero (hsym_mat Y) (hpsd_lin hYK) hi0
    have hw_eq : w = ∑ i, ⟪b i, ⟨w, hw⟩⟫_ℝ • (b i : EuclideanSpace ℝ n) := by
      simpa using congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩).symm
    rw [LinearMap.mem_ker, hw_eq, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hbi_ker i, smul_zero]
  obtain ⟨c, hc_pos, hcoercive⟩ :=
    exists_coercive_on_ker_orthogonal (hsym_mat X) (hpsd_lin (hF.le hXF))
  let TY_clm := TY.toContinuousLinearMap; have hM_pos : 0 < ‖TY_clm‖ + 1 := by positivity
  let ε : ℝ := (2 * c) / (‖TY_clm‖ + 1); have hε_pos : 0 < ε := div_pos (by positivity) hM_pos
  have hquad_orth : ∀ (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n),
      (∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) → W ≤ LinearMap.ker T → ∀ u : EuclideanSpace ℝ n,
        ⟪u, T u⟫_ℝ = ⟪u - W.starProjection u, T (u - W.starProjection u)⟫_ℝ :=
    fun T hTsym hWker u ↦ by
      have hTu₁ : T (W.starProjection u) = 0 := hWker (Submodule.starProjection_apply_mem W u)
      conv_lhs => rw [(add_sub_cancel (W.starProjection u) u).symm]
      rw [map_add, hTu₁, zero_add, inner_add_left, hTsym _ _, hTu₁, inner_zero_left, zero_add]
  have hZ_psd : (2 : ℝ) • X - ε • Y ∈ K := by
    change ((2 : ℝ) • X - ε • Y).toMatrix.PosSemidef
    rw [Matrix.SymmFrobenius.posSemidef_toMatrix_iff]; intro u
    have htoLin : ∀ Z : Matrix.SymmFrobenius n,
        WithLp.toLp 2 (Z.toMatrix *ᵥ u.ofLp) = Matrix.toEuclideanLin Z.toMatrix u := fun _ ↦ rfl
    rw [htoLin]; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right]
    change 0 ≤ 2 * ⟪u, TX u⟫_ℝ - ε * ⟪u, TY u⟫_ℝ
    let u₂ : EuclideanSpace ℝ n := u - W.starProjection u
    rw [hquad_orth TX (hsym_mat X) le_rfl u, hquad_orth TY (hsym_mat Y) hW_le_kerY u]
    have hhigh : ⟪u₂, TY u₂⟫_ℝ ≤ (‖TY_clm‖ + 1) * ‖u₂‖ ^ 2 :=
      (real_inner_le_norm u₂ (TY_clm u₂)).trans <|
        (mul_le_mul_of_nonneg_left (TY_clm.le_opNorm u₂) (norm_nonneg u₂)).trans
          (by nlinarith [sq_nonneg ‖u₂‖])
    have hεM : ε * ((‖TY_clm‖ + 1) * ‖u₂‖ ^ 2) = 2 * c * ‖u₂‖ ^ 2 := by dsimp only [ε]; field_simp
    nlinarith [hcoercive u₂ (Submodule.sub_starProjection_mem_orthogonal u),
      mul_le_mul_of_nonneg_left hhigh hε_pos.le]
  exact (F.smul_mem_iff hε_pos).mp (hF.mem_of_add_mem_left
    (Submodule.smul_mem K ⟨ε, hε_pos.le⟩ hYK) hZ_psd
    (by rw [add_sub_cancel]; exact Submodule.smul_mem F ⟨2, by norm_num⟩ hXF))

theorem exists_proper_isExposedFaceOf_psdCone_fin_two :
    ∃ F : PointedCone ℝ (Matrix.SymmFrobenius (Fin 2)),
      F.IsExposedFaceOf (ProperCone.psdCone (Fin 2) : PointedCone ℝ _) ∧
        (⊥ : PointedCone ℝ _) < F ∧ F < (ProperCone.psdCone (Fin 2) : PointedCone ℝ _) := by
  let K : PointedCone ℝ (Matrix.SymmFrobenius (Fin 2)) := ProperCone.psdCone (Fin 2)
  let V := Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1
  let E00 := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0
  have hV_dual : V ∈ PointedCone.innerDual (K : Set _) := PointedCone.mem_innerDual_iff.mpr
    fun X hX ↦ inner_nonneg_of_mem_psdCone hX (symmSingle_self_mem_psdCone 1)
  refine ⟨K.exposeBy V, ⟨V, hV_dual, rfl⟩, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]; push Not
    refine ⟨E00, PointedCone.mem_exposeBy_iff.mpr ⟨symmSingle_self_mem_psdCone 0, ?_⟩,
      Matrix.SymmFrobenius.symmSingle_ne_zero 0 0⟩
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right E00 1]
    exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by decide))
      (Or.inl (by decide))
  · rw [PointedCone.exposeBy_lt_iff, PointedCone.mem_orthSubmodule_iff]; push Not
    refine ⟨V, symmSingle_self_mem_psdCone 1, ?_⟩
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right V 1,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]; exact one_ne_zero

/-- Closed three-dimensional "teardrop" proper cone possessing a non-exposed extreme ray. -/
def teardropCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 2 ∧ max (-x.ofLp 1) 0 ^ 2 ≤ x.ofLp 0 * x.ofLp 2}
  add_mem' {a b} ha hb := by
    obtain ⟨ha0, ha2, haq⟩ := ha; obtain ⟨hb0, hb2, hbq⟩ := hb
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply]
    refine ⟨add_nonneg ha0 hb0, add_nonneg ha2 hb2, ?_⟩
    let p : ℝ := max (-a.ofLp 1) 0; let q : ℝ := max (-b.ofLp 1) 0
    have hmax_le : max (-(a.ofLp 1 + b.ofLp 1)) 0 ≤ p + q := max_le
      (by linarith [le_max_left (-a.ofLp 1) 0, le_max_left (-b.ofLp 1) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hsq1 : max (-(a.ofLp 1 + b.ofLp 1)) 0 ^ 2 ≤ (p + q) ^ 2 := by
      nlinarith [le_max_right (-(a.ofLp 1 + b.ofLp 1)) 0]
    have hcross : (2 * p * q) ^ 2 ≤ (a.ofLp 0 * b.ofLp 2 + b.ofLp 0 * a.ofLp 2) ^ 2 := by
      nlinarith [mul_le_mul haq hbq (sq_nonneg q) (mul_nonneg ha0 ha2),
        sq_nonneg (a.ofLp 0 * b.ofLp 2 - b.ofLp 0 * a.ofLp 2)]
    nlinarith [mul_nonneg ha0 hb2, mul_nonneg hb0 ha2, le_max_right (-a.ofLp 1) 0,
      le_max_right (-b.ofLp 1) 0]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    obtain ⟨ha0, ha2, haq⟩ := ha; have hc : 0 ≤ (c : ℝ) := c.2
    change 0 ≤ c.1 * a.ofLp 0 ∧ 0 ≤ c.1 * a.ofLp 2 ∧
      max (-(c.1 * a.ofLp 1)) 0 ^ 2 ≤ (c.1 * a.ofLp 0) * (c.1 * a.ofLp 2)
    have hmax : max (-(c.1 * a.ofLp 1)) 0 = c.1 * max (-a.ofLp 1) 0 := by
      rw [show -(c.1 * a.ofLp 1) = c.1 * (-a.ofLp 1) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
    exact ⟨mul_nonneg hc ha0, mul_nonneg hc ha2, by
      rw [hmax]; nlinarith [mul_le_mul_of_nonneg_left haq (sq_nonneg c.1)]⟩
  isClosed' := (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)).inter <|
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 2)).inter <|
      isClosed_le (((PiLp.continuous_apply 2 _ 1).neg.max continuous_const).pow 2)
        ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 2))

lemma teardropCone_def :
    (teardropCone : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 2 ∧ max (-x.ofLp 1) 0 ^ 2 ≤ x.ofLp 0 * x.ofLp 2} := by rfl

@[simp, grind =] lemma mem_teardropCone_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ teardropCone ↔
      0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 2 ∧ max (-x.ofLp 1) 0 ^ 2 ≤ x.ofLp 0 * x.ofLp 2 := by rfl

/-- `ProperCone.teardropCone` possesses a genuine face that is not an exposed face. -/
theorem exists_isFaceOf_not_isExposedFaceOf_teardropCone :
    ∃ F : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)),
      F.IsFaceOf (teardropCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ F.IsExposedFaceOf (teardropCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | x.ofLp 0 = 0 ∧ x.ofLp 1 = 0 ∧ 0 ≤ x.ofLp 2}
  let R : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) := PointedCone.ofConeComb S ⟨0, by simp [S]⟩
    fun x hx y hy a ha b hb ↦ by
      simp only [S, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hx.1, hx.2.1, hy.1, hy.2.1, mul_zero, add_zero, true_and]
      exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)
  have hmemR : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ∈ R ↔ x ∈ S := fun {_} ↦ Iff.rfl
  refine ⟨R, PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (fun x hx ↦ let ⟨h0, h1, h2⟩ := hmemR.mp hx;
      mem_teardropCone_iff.mpr ⟨h0.ge, h2, by simp [h0, h1]⟩) fun {x y} hx hy hxy ↦ ?_, ?_⟩
  · obtain ⟨hx0, hx2, hxq⟩ := mem_teardropCone_iff.mp hx
    obtain ⟨hy0, _, hyq⟩ := mem_teardropCone_iff.mp hy
    obtain ⟨hxy0, hxy1, _⟩ := hmemR.mp hxy
    simp only [WithLp.ofLp_add, Pi.add_apply] at hxy0 hxy1
    have hx0_eq : x.ofLp 0 = 0 := by linarith
    have hy0_eq : y.ofLp 0 = 0 := by linarith
    rw [hx0_eq, zero_mul] at hxq; rw [hy0_eq, zero_mul] at hyq
    have h0max : ∀ u : ℝ, max (-u) 0 ^ 2 ≤ 0 → 0 ≤ u := fun u hu ↦ by
      have : max (-u) 0 = 0 := by nlinarith [le_max_right (-u) 0]
      linarith [le_max_left (-u) 0]
    exact hmemR.mpr ⟨hx0_eq, by linarith [h0max _ hxq, h0max _ hyq], hx2⟩
  · rintro ⟨v, hv_dual, hv_exp⟩
    have hin : ∀ a b c : ℝ, ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ =
        a * v.ofLp 0 + b * v.ofLp 1 + c * v.ofLp 2 := fun a b c ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]; ring
    have he3_R : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ R := hmemR.mpr (by simp [S])
    have hv2 : v.ofLp 2 = 0 := by
      linarith [(PointedCone.mem_exposeBy_iff.mp (hv_exp.symm ▸ he3_R)).2, hin 0 0 1]
    have he2_K : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        (teardropCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) := by
      change (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ teardropCone; simp
    have hv1_ne : v.ofLp 1 ≠ 0 := fun hv10 ↦ (by simp [hmemR, S] : (!₂[0, 1, 0] : _) ∉ R) <|
      hv_exp ▸ PointedCone.mem_exposeBy_iff.mpr ⟨he2_K, by linarith [hin 0 1 0]⟩
    have hv1_pos : 0 < v.ofLp 1 := lt_of_le_of_ne
      (by linarith [PointedCone.mem_innerDual_iff.mp hv_dual he2_K, hin 0 1 0]) hv1_ne.symm
    let d : ℝ := 2 * (|v.ofLp 0| + 1); have hd : 0 < d := by positivity
    let t : ℝ := v.ofLp 1 / d; have ht_pos : 0 < t := div_pos hv1_pos hd
    let pt : EuclideanSpace ℝ (Fin 3) := !₂[t ^ 2, -t, 1]
    have hpt_K : pt ∈ (teardropCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) := by
      change pt ∈ teardropCone; rw [mem_teardropCone_iff]
      exact ⟨sq_nonneg t, zero_le_one, by simp [pt, max_eq_left ht_pos.le]⟩
    have hpt_pair : 0 ≤ ⟪pt, v⟫_ℝ := PointedCone.mem_innerDual_iff.mp hv_dual hpt_K
    have hp_val : ⟪pt, v⟫_ℝ = t * (t * v.ofLp 0 - v.ofLp 1) := by
      rw [hin (t ^ 2) (-t) 1, hv2]; ring
    have htd : t * d = v.ofLp 1 := div_mul_cancel₀ _ hd.ne'
    have hneg : (t * v.ofLp 0 - v.ofLp 1) * d < 0 := by
      have : (t * v.ofLp 0 - v.ofLp 1) * d = (t * d) * v.ofLp 0 - v.ofLp 1 * d := by ring
      rw [this, htd]; dsimp only [d]; nlinarith [le_abs_self (v.ofLp 0), abs_nonneg (v.ofLp 0)]
    nlinarith [mul_neg_of_pos_of_neg ht_pos (by nlinarith : t * v.ofLp 0 - v.ofLp 1 < 0)]

/-- The closed proper cone `ProperCone.teardropCone` in `ℝ³` is not facially exposed. -/
theorem not_isFaciallyExposed_teardropCone :
    ¬ (teardropCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))).IsFaciallyExposed := fun h ↦
  let ⟨_, hF, hnot⟩ := exists_isFaceOf_not_isExposedFaceOf_teardropCone; hnot (h hF)
end ProperCone
