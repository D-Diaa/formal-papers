module

public import PaperLib.Analysis.CStarCategory.Ideal

/-!
# Minimal Unitization of $C^*$-Categories

This module constructs the minimal unitization $\mathcal{A}^+$ of a (possibly non-unital) complex
$C^*$-category $\mathcal{A}$, adjoining an identity morphism via the minimal $C^*$-algebra
unitization $\mathcal{A}(x, x) \oplus \mathbb{C}$ solely at objects $x$ whose endomorphism algebra
lacks a two-sided unit, while leaving already-unital diagonal morphism spaces and all off-diagonal
morphism spaces unchanged.

We show that $\mathcal{A}^+$ is a unital $C^*$-category containing $\mathcal{A}$ both via the
canonical faithful isometric $C^*$-functor `CStarCategory.toMinimalUnitization` and as a bundled
essential two-sided $C^*$-ideal `CStarCategory.minimalUnitizationIdeal` cut out by vanishing of the
scalar coordinate. We establish the universal extension `CStarFunctor.liftMinimalUnitization` of any
$C^*$-functor into a unital $C^*$-category, characterize and prove uniqueness of unital extensions,
construct a unitary equivalence $\mathcal{A} \simeq_{\mathrm{u}} \mathcal{A}^+$ when $\mathcal{A}$
is already unital, and provide `[Nontrivial]` non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

* `CStarCategory.HasEndUnit`, `CStarCategory.isUnital_iff_forall_hasEndUnit`,
  `CStarCategory.hasEndUnit_op_iff`, `CStarCategory.starHom_endUnit`,
  `CStarCategory.comp_endUnit_right`, `CStarCategory.endUnit_comp_left`
* `CStarCategory.MinimalUnitizationHom`, `CStarCategory.minimalUnitization`,
  `CStarCategory.instHasIdentitiesMinimalUnitization`, `CStarCategory.minimalUnitization_isUnital`
* `CStarCategory.toMinimalUnitization`, `CStarCategory.toMinimalUnitization_isFaithful`,
  `CStarCategory.toMinimalUnitization_norm_map`, `CStarCategory.toMinimalUnitization_isometry`,
  `CStarCategory.minimalUnitization_eq_toMinimalUnitization_add_smul_idObj`,
  `CStarCategory.comp_toMinimalUnitization_right`, `CStarCategory.comp_toMinimalUnitization_left`,
  `CStarCategory.toMinimalUnitization_essential`
* `CStarCategory.minimalUnitizationIdeal`, `CStarCategory.minimalUnitizationIdeal_isEssential`,
  `CStarCategory.minimalUnitizationIdeal_eq_top_iff`
* `CStarCategory.minimalUnitizationUnitizationEquiv`,
  `CStarCategory.minimalUnitizationHomEquivOfNe`,
  `CStarCategory.minimalUnitizationHomEquivOfHasEndUnit`
* `CStarFunctor.liftMinimalUnitization`, `CStarFunctor.liftMinimalUnitization_isUnital_iff`,
  `CStarFunctor.liftMinimalUnitization_isUnital`,
  `CStarFunctor.liftMinimalUnitization_isUnital_of_nonUnital`,
  `CStarFunctor.liftMinimalUnitization_comp`,
  `CStarFunctor.liftMinimalUnitization_toMinimalUnitization`,
  `CStarFunctor.comp_liftMinimalUnitization`, `CStarFunctor.liftMinimalUnitization_unique`,
  `CStarFunctor.existsUnique_liftMinimalUnitization`
* `CStarCategory.minimalUnitizationUnitaryEquiv`,
  `CStarCategory.opMinimalUnitizationFunctor`, `CStarCategory.minimalUnitizationOpFunctor`,
  `CStarCategory.opMinimalUnitizationUnitaryEquiv`
* `CStarCategory.hasEndUnit_ofCStarAlgebra_complex`,
  `CStarCategory.not_hasEndUnit_ofCStarAlgebra_zeroAtInfty`,
  `CStarCategory.not_liftMinimalUnitization_isUnital_of_hasEndUnit`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace CStarCategory

/-! ### Local endomorphism units and morphism spaces of the minimal unitization -/

section MinimalUnitization

variable (A : CStarCategory.{u, v})

/-- Predicate asserting that the endomorphism algebra `A.Hom x x` admits a two-sided identity. -/
def HasEndUnit (x : A.Obj) : Prop :=
  ∃ e : A.Hom x x, (∀ f : A.Hom x x, A.comp e f = f) ∧ (∀ f : A.Hom x x, A.comp f e = f)

lemma hasEndUnit_def (x : A.Obj) :
    A.HasEndUnit x = ∃ e : A.Hom x x,
      (∀ f : A.Hom x x, A.comp e f = f) ∧ (∀ f : A.Hom x x, A.comp f e = f) := rfl

@[simp, grind =] lemma hasEndUnit_iff (x : A.Obj) :
    A.HasEndUnit x ↔ ∃ e : A.Hom x x,
      (∀ f : A.Hom x x, A.comp e f = f) ∧ (∀ f : A.Hom x x, A.comp f e = f) := Iff.rfl

/-- Every object in a unital $C^*$-category admits a two-sided endomorphism unit. -/
theorem hasEndUnit_of_hasIdentities [A.HasIdentities] (x : A.Obj) : A.HasEndUnit x :=
  ⟨A.idObj x, fun f ↦ A.idObj_comp f, fun f ↦ A.comp_idObj f⟩

/-- Uniqueness of a two-sided endomorphism identity in `A.Hom x x`. -/
theorem endUnit_unique {x : A.Obj} {e₁ e₂ : A.Hom x x}
    (hl₁ : ∀ f : A.Hom x x, A.comp e₁ f = f) (hr₂ : ∀ f : A.Hom x x, A.comp f e₂ = f) :
    e₁ = e₂ :=
  (hr₂ e₁).symm.trans (hl₁ e₂)

/-- Any right identity of `A.Hom x x` is automatically self-adjoint. -/
theorem starHom_endUnit {x : A.Obj} {e : A.Hom x x}
    (hr : ∀ f : A.Hom x x, A.comp f e = f) : A.starHom e = e := by
  calc A.starHom e = A.comp (A.starHom e) e := (hr _).symm
    _ = A.starHom (A.comp (A.starHom e) e) := by rw [A.starHom_comp, A.starHom_involutive]
    _ = A.starHom (A.starHom e) := by rw [hr]
    _ = e := A.starHom_involutive e

/-- Any right identity of `A.Hom x x` acts as a right identity on all morphisms out of `x`. -/
theorem comp_endUnit_right {x y : A.Obj} {e : A.Hom x x}
    (hr : ∀ f : A.Hom x x, A.comp f e = f) (f : A.Hom x y) : A.comp f e = f := by
  obtain ⟨v, w, -, -, rfl, -⟩ := A.exists_comp_right_eq f
  rw [A.comp_assoc, hr]

/-- Any left identity of `A.Hom x x` acts as a left identity on all morphisms into `x`. -/
theorem endUnit_comp_left {w x : A.Obj} {e : A.Hom x x}
    (hl : ∀ f : A.Hom x x, A.comp e f = f) (g : A.Hom w x) : A.comp e g = g := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq g
  rw [← A.comp_assoc, hl]

/-- A $C^*$-category is unital if and only if every object admits a two-sided endomorphism unit. -/
theorem isUnital_iff_forall_hasEndUnit :
    A.IsUnital ↔ ∀ x : A.Obj, A.HasEndUnit x := by
  refine ⟨fun ⟨h⟩ x ↦ @hasEndUnit_of_hasIdentities A h x, fun h ↦ ?_⟩
  classical
  exact ⟨{ idObj := fun x ↦ Classical.choose (h x)
           idObj_comp := fun {x y} f ↦ A.endUnit_comp_left (Classical.choose_spec (h y)).1 f
           comp_idObj := fun {x y} f ↦ A.comp_endUnit_right (Classical.choose_spec (h x)).2 f }⟩

/-- An object admits a two-sided endomorphism unit in `A.op` if and only if it does in `A`. -/
theorem hasEndUnit_op_iff (x : A.Obj) : A.op.HasEndUnit x ↔ A.HasEndUnit x :=
  ⟨fun ⟨e, hl, hr⟩ ↦ ⟨e, hr, hl⟩, fun ⟨e, hl, hr⟩ ↦ ⟨e, hr, hl⟩⟩

/-- Morphism space of the minimal unitization `A.minimalUnitization`: isomorphic to
`Unitization ℂ (A.Hom x x)` when `x = y` and `A.Hom x x` has no two-sided unit, and to `A.Hom x y`
otherwise. -/
@[ext]
structure MinimalUnitizationHom (A : CStarCategory.{u, v}) (x y : A.Obj) where
  /-- Scalar component, forced to vanish unless `x = y` and `A.Hom x x` is non-unital. -/
  fst : ℂ
  /-- Morphism component in `A.Hom x y`. -/
  snd : A.Hom x y
  /-- Vanishing condition on `fst` outside non-unital diagonal components. -/
  fst_eq_zero : ¬ (x = y ∧ ¬ A.HasEndUnit x) → fst = 0

namespace MinimalUnitizationHom

variable {A}

lemma toProd_injective {x y : A.Obj} :
    Function.Injective (fun f : MinimalUnitizationHom A x y ↦ (f.fst, f.snd)) :=
  fun _ _ h ↦ MinimalUnitizationHom.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Off-diagonal morphisms in `MinimalUnitizationHom A x y` have zero scalar part. -/
theorem fst_eq_zero_of_ne {x y : A.Obj} (h : x ≠ y) (f : MinimalUnitizationHom A x y) :
    f.fst = 0 := f.fst_eq_zero (fun hc ↦ h hc.1)

/-- Diagonal morphisms at an already-unital object have zero scalar part. -/
theorem fst_eq_zero_of_hasEndUnit {x : A.Obj} (hx : A.HasEndUnit x)
    (f : MinimalUnitizationHom A x x) : f.fst = 0 := f.fst_eq_zero (fun hc ↦ hc.2 hx)

/-- Canonical embedding of a diagonal morphism `MinimalUnitizationHom A x x` into
`Unitization ℂ (A.Hom x x)`. -/
noncomputable def toUnitization {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    Unitization ℂ (A.Hom x x) :=
  Unitization.inl f.fst + (f.snd : Unitization ℂ (A.Hom x x))

lemma toUnitization_def {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    f.toUnitization = Unitization.inl f.fst + (f.snd : Unitization ℂ (A.Hom x x)) := rfl
@[simp, grind =] lemma toUnitization_fst {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    (toUnitization f).fst = f.fst := by simp [toUnitization]
@[simp, grind =] lemma toUnitization_snd {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    (toUnitization f).snd = f.snd := by simp [toUnitization]

/-- Injectivity of `MinimalUnitizationHom.toUnitization` on diagonal morphisms. -/
theorem toUnitization_injective {x : A.Obj} :
    Function.Injective (@toUnitization A x) := fun _ _ h ↦
  MinimalUnitizationHom.ext
    (by simpa using congrArg (fun u : Unitization ℂ (A.Hom x x) ↦ u.fst) h)
    (by simpa using congrArg (fun u : Unitization ℂ (A.Hom x x) ↦ u.snd) h)

/-- Norm function on `MinimalUnitizationHom A x y`. -/
noncomputable def homNorm {x y : A.Obj} (f : MinimalUnitizationHom A x y) : ℝ := by
  classical
  exact if h : x = y then
    ‖Unitization.inl f.fst + ((h ▸ f.snd : A.Hom x x) : Unitization ℂ (A.Hom x x))‖
  else ‖f.snd‖

private lemma homNorm_diag {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    homNorm f = ‖toUnitization f‖ := by classical simp [homNorm, toUnitization]
private lemma homNorm_of_ne {x y : A.Obj} (h : x ≠ y) (f : MinimalUnitizationHom A x y) :
    homNorm f = ‖f.snd‖ := by classical simp [homNorm, h]

private lemma homNorm_eq_snd_of_fst_zero {x y : A.Obj} {f : MinimalUnitizationHom A x y}
    (hf : f.fst = 0) : homNorm f = ‖f.snd‖ := by
  by_cases hxy : x = y
  · rcases hxy with rfl
    rw [homNorm_diag, toUnitization, hf, Unitization.inl_zero, zero_add, Unitization.norm_inr]
  · exact homNorm_of_ne hxy f

/-- Additive commutative group structure on `MinimalUnitizationHom A x y`. -/
instance instAddCommGroup (x y : A.Obj) : AddCommGroup (MinimalUnitizationHom A x y) :=
  let _ : Zero (MinimalUnitizationHom A x y) := ⟨⟨0, 0, fun _ ↦ rfl⟩⟩
  let _ : Add (MinimalUnitizationHom A x y) :=
    ⟨fun f g ↦ ⟨f.fst + g.fst, f.snd + g.snd, fun h ↦ by simp [f.fst_eq_zero h, g.fst_eq_zero h]⟩⟩
  let _ : Neg (MinimalUnitizationHom A x y) :=
    ⟨fun f ↦ ⟨-f.fst, -f.snd, fun h ↦ by simp [f.fst_eq_zero h]⟩⟩
  let _ : Sub (MinimalUnitizationHom A x y) :=
    ⟨fun f g ↦ ⟨f.fst - g.fst, f.snd - g.snd, fun h ↦ by simp [f.fst_eq_zero h, g.fst_eq_zero h]⟩⟩
  let _ : SMul ℕ (MinimalUnitizationHom A x y) :=
    ⟨fun n f ↦ ⟨n • f.fst, n • f.snd, fun h ↦ by simp [f.fst_eq_zero h]⟩⟩
  let _ : SMul ℤ (MinimalUnitizationHom A x y) :=
    ⟨fun n f ↦ ⟨n • f.fst, n • f.snd, fun h ↦ by simp [f.fst_eq_zero h]⟩⟩
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] lemma fst_zero (x y : A.Obj) : (0 : MinimalUnitizationHom A x y).fst = 0 := rfl
@[simp, grind =] lemma snd_zero (x y : A.Obj) : (0 : MinimalUnitizationHom A x y).snd = 0 := rfl
@[simp, grind =] lemma fst_add {x y : A.Obj} (f g : MinimalUnitizationHom A x y) :
    (f + g).fst = f.fst + g.fst := rfl
@[simp, grind =] lemma snd_add {x y : A.Obj} (f g : MinimalUnitizationHom A x y) :
    (f + g).snd = f.snd + g.snd := rfl
@[simp, grind =] lemma fst_neg {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    (-f).fst = -f.fst := rfl
@[simp, grind =] lemma snd_neg {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    (-f).snd = -f.snd := rfl
@[simp, grind =] lemma fst_sub {x y : A.Obj} (f g : MinimalUnitizationHom A x y) :
    (f - g).fst = f.fst - g.fst := rfl
@[simp, grind =] lemma snd_sub {x y : A.Obj} (f g : MinimalUnitizationHom A x y) :
    (f - g).snd = f.snd - g.snd := rfl

/-- Complex vector space structure on `MinimalUnitizationHom A x y`. -/
instance instModule (x y : A.Obj) : Module ℂ (MinimalUnitizationHom A x y) :=
  let _ : SMul ℂ (MinimalUnitizationHom A x y) :=
    ⟨fun c f ↦ ⟨c * f.fst, c • f.snd, fun h ↦ by simp [f.fst_eq_zero h]⟩⟩
  toProd_injective.module ℂ
    { toFun := fun f ↦ (f.fst, f.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp, grind =] lemma fst_smul {x y : A.Obj} (c : ℂ) (f : MinimalUnitizationHom A x y) :
    (c • f).fst = c * f.fst := rfl
@[simp, grind =] lemma snd_smul {x y : A.Obj} (c : ℂ) (f : MinimalUnitizationHom A x y) :
    (c • f).snd = c • f.snd := rfl

@[simp, grind =] lemma toUnitization_zero {x : A.Obj} :
    toUnitization (0 : MinimalUnitizationHom A x x) = 0 := by simp [toUnitization]
@[simp, grind =] lemma toUnitization_add {x : A.Obj} (f g : MinimalUnitizationHom A x x) :
    toUnitization (f + g) = toUnitization f + toUnitization g := by
  simp only [toUnitization, fst_add, snd_add, Unitization.inl_add, Unitization.inr_add]; abel
@[simp, grind =] lemma toUnitization_neg {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    toUnitization (-f) = -toUnitization f := by simp [toUnitization, neg_add_rev, add_comm]
@[simp, grind =] lemma toUnitization_sub {x : A.Obj} (f g : MinimalUnitizationHom A x x) :
    toUnitization (f - g) = toUnitization f - toUnitization g := by
  simp only [toUnitization, fst_sub, snd_sub, Unitization.inl_sub, Unitization.inr_sub]; abel
@[simp, grind =] lemma toUnitization_smul {x : A.Obj} (c : ℂ) (f : MinimalUnitizationHom A x x) :
    toUnitization (c • f) = c • toUnitization f := by
  simp only [toUnitization, fst_smul, snd_smul, Unitization.inr_smul,
    ← Unitization.algebraMap_eq_inl, Algebra.smul_def, map_mul, mul_add]

/-- Bundled `AddGroupNorm` on `MinimalUnitizationHom A x y`. -/
noncomputable def addGroupNorm (x y : A.Obj) : AddGroupNorm (MinimalUnitizationHom A x y) where
  toFun := homNorm
  map_zero' := by
    by_cases hxy : x = y
    · rcases hxy with rfl; rw [homNorm_diag, toUnitization_zero, norm_zero]
    · rw [homNorm_of_ne hxy, snd_zero, norm_zero]
  add_le' f g := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      simpa [homNorm_diag, toUnitization_add] using norm_add_le (toUnitization f) (toUnitization g)
    · simpa [homNorm_of_ne hxy] using norm_add_le f.snd g.snd
  neg' f := by
    by_cases hxy : x = y
    · rcases hxy with rfl; rw [homNorm_diag, toUnitization_neg, norm_neg, homNorm_diag]
    · rw [homNorm_of_ne hxy, snd_neg, norm_neg, homNorm_of_ne hxy]
  eq_zero_of_map_eq_zero' f hf := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      rw [homNorm_diag, norm_eq_zero] at hf
      exact toUnitization_injective (hf.trans toUnitization_zero.symm)
    · rw [homNorm_of_ne hxy, norm_eq_zero] at hf
      exact MinimalUnitizationHom.ext (f.fst_eq_zero_of_ne hxy) hf

/-- Normed additive commutative group structure on `MinimalUnitizationHom A x y`. -/
noncomputable instance instNormedAddCommGroup (x y : A.Obj) :
    NormedAddCommGroup (MinimalUnitizationHom A x y) :=
  (addGroupNorm x y).toNormedAddCommGroup

/-- On diagonal morphism spaces, `‖f‖` equals the minimal unitization norm `‖f.toUnitization‖`. -/
theorem norm_diag {x : A.Obj} (f : MinimalUnitizationHom A x x) : ‖f‖ = ‖f.toUnitization‖ :=
  homNorm_diag f

/-- On off-diagonal morphism spaces, `‖f‖` equals `‖f.snd‖`. -/
theorem norm_of_ne {x y : A.Obj} (h : x ≠ y) (f : MinimalUnitizationHom A x y) : ‖f‖ = ‖f.snd‖ :=
  homNorm_of_ne h f

/-- Any morphism in `MinimalUnitizationHom A x y` with zero scalar part has norm `‖f.snd‖`. -/
theorem norm_eq_norm_snd_of_fst_eq_zero {x y : A.Obj} {f : MinimalUnitizationHom A x y}
    (hf : f.fst = 0) : ‖f‖ = ‖f.snd‖ :=
  homNorm_eq_snd_of_fst_zero hf

/-- Complex normed space structure on `MinimalUnitizationHom A x y`. -/
noncomputable instance instNormedSpace (x y : A.Obj) :
    NormedSpace ℂ (MinimalUnitizationHom A x y) where
  norm_smul_le c f := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      simpa [norm_diag, toUnitization_smul] using norm_smul_le c (toUnitization f)
    · simpa [norm_of_ne hxy] using norm_smul_le c f.snd

/-- Continuity of the scalar coordinate `fst : MinimalUnitizationHom A x y → ℂ`. -/
theorem continuous_fst (x y : A.Obj) :
    Continuous (fun f : MinimalUnitizationHom A x y ↦ f.fst) := by
  by_cases hxy : x = y
  · rcases hxy with rfl
    have hiso : Isometry (@toUnitization A x) := Isometry.of_dist_eq fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm, norm_diag, toUnitization_sub]
    simpa only [Function.comp_def, toUnitization_fst] using
      Unitization.continuous_fst.comp hiso.continuous
  · have hconst : (fun f : MinimalUnitizationHom A x y ↦ f.fst) = fun _ ↦ (0 : ℂ) :=
      funext fun f ↦ f.fst_eq_zero_of_ne hxy
    rw [hconst]
    exact continuous_const

/-- Completeness of the morphism space `MinimalUnitizationHom A x y`. -/
instance instCompleteSpace (x y : A.Obj) : CompleteSpace (MinimalUnitizationHom A x y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hxy : x = y
  · rcases hxy with rfl
    have hu' : CauchySeq (fun n ↦ toUnitization (u n)) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa [dist_eq_norm, norm_diag, toUnitization_sub] using hN m hm n hn⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu'
    have hv_fst : A.HasEndUnit x → v.fst = 0 := fun h ↦ by
      have htend : Filter.Tendsto (fun n ↦ (toUnitization (u n)).fst) Filter.atTop (nhds v.fst) :=
        Unitization.continuous_fst.continuousAt.tendsto.comp hv
      have hzero : (fun n ↦ (toUnitization (u n)).fst) = fun _ ↦ (0 : ℂ) :=
        funext fun n ↦ by simp [(u n).fst_eq_zero_of_hasEndUnit h]
      exact tendsto_nhds_unique (hzero ▸ htend) tendsto_const_nhds
    let lim : MinimalUnitizationHom A x x :=
      ⟨v.fst, v.snd, fun h ↦ hv_fst (not_not.mp fun hn ↦ h ⟨rfl, hn⟩)⟩
    refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    exact ⟨N, fun n hn ↦ by
      have hEq : toUnitization lim = v := Unitization.inl_fst_add_inr_snd_eq v
      simpa [dist_eq_norm, norm_diag, toUnitization_sub, hEq] using hN n hn⟩
  · have hu' : CauchySeq (fun n ↦ (u n).snd) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa [dist_eq_norm, norm_of_ne hxy] using hN m hm n hn⟩
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨⟨0, b, fun _ ↦ rfl⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm, norm_of_ne hxy] using hN n hn⟩

/-- Composition of morphisms in `A.minimalUnitization`. -/
noncomputable def compHom {x y z : A.Obj}
    (g : MinimalUnitizationHom A y z) (f : MinimalUnitizationHom A x y) :
    MinimalUnitizationHom A x z where
  fst := g.fst * f.fst
  snd := by
    classical
    exact A.comp g.snd f.snd +
      (if h : y = z then h ▸ (g.fst • f.snd) else 0) +
      (if h : x = y then h ▸ (f.fst • g.snd) else 0)
  fst_eq_zero h := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      by_cases hyz : x = z
      · rcases hyz with rfl; simp [g.fst_eq_zero h]
      · simp [g.fst_eq_zero_of_ne hyz]
    · simp [f.fst_eq_zero_of_ne hxy]

/-- Contravariant involution on morphisms in `A.minimalUnitization`. -/
noncomputable def starMap {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    MinimalUnitizationHom A y x where
  fst := star f.fst
  snd := A.starHom f.snd
  fst_eq_zero h := by
    have h' : ¬ (x = y ∧ ¬ A.HasEndUnit x) := by rintro ⟨rfl, hx⟩; exact h ⟨rfl, hx⟩
    simp [f.fst_eq_zero h']

@[simp, grind =] lemma compHom_fst {x y z : A.Obj} (g : MinimalUnitizationHom A y z)
    (f : MinimalUnitizationHom A x y) : (compHom g f).fst = g.fst * f.fst := rfl
@[simp, grind =] lemma starMap_fst {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    (starMap f).fst = star f.fst := rfl
@[simp, grind =] lemma starMap_snd {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    (starMap f).snd = A.starHom f.snd := rfl

@[simp, grind =] lemma toUnitization_compHom {x : A.Obj} (g f : MinimalUnitizationHom A x x) :
    toUnitization (compHom g f) = toUnitization g * toUnitization f := by
  classical
  refine Unitization.ext (by simp [toUnitization]) ?_
  simp only [toUnitization, compHom, dite_true, Unitization.fst_add, Unitization.fst_inl,
    Unitization.fst_inr, add_zero, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr,
    zero_add, Unitization.snd_mul, BanachStarCategory.end_mul_def]
  abel

@[simp, grind =] lemma toUnitization_starMap {x : A.Obj} (f : MinimalUnitizationHom A x x) :
    toUnitization (starMap f) = star (toUnitization f) := by
  ext <;> simp [toUnitization, BanachStarCategory.end_star_def]

private lemma norm_comp_add_smul_le {x y : A.Obj} (f : A.Hom x y)
    (u : Unitization ℂ (A.Hom x x)) : ‖A.comp f u.snd + u.fst • f‖ ≤ ‖f‖ * ‖u‖ := by
  let l := CStarAlgebra.approximateUnit (A.Hom x x)
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  have : l.NeBot := hl.neBot
  have htend : Filter.Tendsto (fun e : A.Hom x x ↦ ‖A.comp f (A.comp u.snd e + u.fst • e)‖)
      l (nhds ‖A.comp f u.snd + u.fst • f‖) :=
    ((A.tendsto_comp_approxUnit_right (A.comp f u.snd + u.fst • f)
      hl.toIsApproximateUnit).norm).congr fun e ↦ congrArg norm (by
        simp [A.comp_add, A.add_comp, A.comp_smul, A.smul_comp, A.comp_assoc])
  refine le_of_tendsto htend ?_
  filter_upwards [hl.eventually_norm] with e he
  have hmul : ‖A.comp u.snd e + u.fst • e‖ ≤ ‖u‖ := by
    let T : A.Hom x x →L[ℂ] A.Hom x x :=
      algebraMap ℂ (A.Hom x x →L[ℂ] A.Hom x x) u.fst + ContinuousLinearMap.mul ℂ (A.Hom x x) u.snd
    have hnorm : ‖T‖ ≤ ‖u‖ := (Unitization.norm_eq_sup u).symm ▸ le_sup_right
    have heq : T e = A.comp u.snd e + u.fst • e := by
      simp [T, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_apply',
        BanachStarCategory.end_mul_def, add_comm]
    calc ‖A.comp u.snd e + u.fst • e‖ = ‖T e‖ := by rw [heq]
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ ≤ ‖u‖ * 1 := mul_le_mul hnorm he (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ := mul_one _
  exact (A.norm_comp_le f _).trans (mul_le_mul_of_nonneg_left hmul (norm_nonneg _))

lemma norm_compHom_le {x y z : A.Obj} (g : MinimalUnitizationHom A y z)
    (f : MinimalUnitizationHom A x y) : ‖compHom g f‖ ≤ ‖g‖ * ‖f‖ := by
  classical
  by_cases hxy : x = y
  · rcases hxy with rfl
    by_cases hyz : x = z
    · rcases hyz with rfl
      simpa [norm_diag, toUnitization_compHom] using norm_mul_le (toUnitization g) (toUnitization f)
    · rw [norm_of_ne hyz, norm_of_ne hyz, norm_diag]
      simpa [compHom, hyz, toUnitization_snd, toUnitization_fst] using
        norm_comp_add_smul_le g.snd (toUnitization f)
  · by_cases hyz : y = z
    · rcases hyz with rfl
      rw [norm_of_ne hxy, norm_diag, norm_of_ne hxy]
      have hstar : ‖(compHom g f).snd‖ =
          ‖A.comp (A.starHom f.snd) (star (toUnitization g)).snd +
            (star (toUnitization g)).fst • A.starHom f.snd‖ := by
        rw [← A.norm_starHom]
        simp [compHom, hxy, toUnitization, A.starHom_add, A.starHom_smul, A.starHom_comp,
          BanachStarCategory.end_star_def]
      rw [hstar]
      calc _ ≤ ‖A.starHom f.snd‖ * ‖star (toUnitization g)‖ :=
            norm_comp_add_smul_le (A.starHom f.snd) (star (toUnitization g))
        _ = ‖toUnitization g‖ * ‖f.snd‖ := by rw [A.norm_starHom, norm_star, mul_comm]
    · have hgf_fst : (compHom g f).fst = 0 := by simp [f.fst_eq_zero_of_ne hxy]
      rw [norm_eq_norm_snd_of_fst_eq_zero hgf_fst, norm_of_ne hyz, norm_of_ne hxy]
      simpa [compHom, hxy, hyz] using A.norm_comp_le g.snd f.snd

lemma compHom_assoc {w x y z : A.Obj}
    (f : MinimalUnitizationHom A y z) (g : MinimalUnitizationHom A x y)
    (h : MinimalUnitizationHom A w x) :
    compHom (compHom f g) h = compHom f (compHom g h) := by
  classical
  ext
  · exact mul_assoc _ _ _
  · by_cases hwx : w = x <;> by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hwx hxy hyz
      exact congrArg MinimalUnitizationHom.snd
        (toUnitization_injective (by simp [toUnitization_compHom, mul_assoc]))
    · subst hwx hxy
      simp only [compHom, hyz, dite_false, dite_true, fst_eq_zero_of_ne hyz f, zero_smul,
        add_zero, A.comp_add, A.add_comp, A.comp_smul, A.smul_comp, A.comp_assoc, smul_add,
        smul_smul, mul_comm]; abel
    · subst hwx hyz
      simp only [compHom, hxy, dite_false, dite_true, fst_eq_zero_of_ne hxy g, mul_zero,
        zero_smul, add_zero, A.comp_add, A.add_comp, A.comp_smul, A.smul_comp, A.comp_assoc,
        smul_add, smul_smul, mul_comm]; abel
    · subst hwx
      dsimp only [compHom]; split_ifs <;> subst_vars <;>
        simp [fst_eq_zero_of_ne hyz f, fst_eq_zero_of_ne hxy g, A.comp_add, A.comp_smul,
          A.comp_assoc]
    · subst hxy hyz
      simp only [compHom, hwx, dite_false, dite_true, fst_eq_zero_of_ne hwx h, mul_zero,
        zero_smul, add_zero, A.comp_add, A.add_comp, A.comp_smul, A.smul_comp, A.comp_assoc,
        smul_add, smul_smul, mul_comm]; abel
    · subst hxy
      dsimp only [compHom]; split_ifs <;>
        simp [A.comp_add, A.add_comp, A.comp_smul, A.smul_comp, A.comp_assoc]
    · subst hyz
      dsimp only [compHom]; split_ifs <;> subst_vars <;>
        simp [fst_eq_zero_of_ne hwx h, fst_eq_zero_of_ne hxy g, A.add_comp, A.smul_comp,
          A.comp_assoc]
    · dsimp only [compHom]; split_ifs <;> subst_vars <;>
        simp [fst_eq_zero_of_ne hwx h, fst_eq_zero_of_ne hxy g, fst_eq_zero_of_ne hyz f,
          A.comp_assoc]

/-- Identity morphism at object `x` in `A.minimalUnitization`. -/
noncomputable def idHom (A : CStarCategory.{u, v}) (x : A.Obj) : MinimalUnitizationHom A x x := by
  classical
  exact if hx : A.HasEndUnit x then ⟨0, Classical.choose hx, fun _ ↦ rfl⟩
    else ⟨1, 0, fun h ↦ absurd ⟨rfl, hx⟩ h⟩

lemma idHom_comp {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    compHom (idHom A y) f = f := by
  classical
  dsimp only [idHom]
  split_ifs with hy
  · have hspec := Classical.choose_spec hy
    ext
    · simp [f.fst_eq_zero (fun hc ↦ by rcases hc with ⟨rfl, hx⟩; exact hx hy)]
    · by_cases hxy : x = y
      · rcases hxy with rfl
        simp [compHom, A.endUnit_comp_left hspec.1, f.fst_eq_zero_of_hasEndUnit hy]
      · simp [compHom, hxy, A.endUnit_comp_left hspec.1, f.fst_eq_zero_of_ne hxy]
  · by_cases hxy : x = y
    · rcases hxy with rfl; ext <;> simp [compHom]
    · ext <;> simp [compHom, hxy, f.fst_eq_zero_of_ne hxy]

lemma comp_idHom {x y : A.Obj} (f : MinimalUnitizationHom A x y) :
    compHom f (idHom A x) = f := by
  classical
  dsimp only [idHom]
  split_ifs with hx
  · have hspec := Classical.choose_spec hx
    ext
    · simp [f.fst_eq_zero (fun hc ↦ hc.2 hx)]
    · by_cases hxy : x = y
      · rcases hxy with rfl
        simp [compHom, A.comp_endUnit_right hspec.2, f.fst_eq_zero_of_hasEndUnit hx]
      · simp [compHom, hxy, A.comp_endUnit_right hspec.2, f.fst_eq_zero_of_ne hxy]
  · by_cases hxy : x = y
    · rcases hxy with rfl; ext <;> simp [compHom]
    · ext <;> simp [compHom, hxy, f.fst_eq_zero_of_ne hxy]

end MinimalUnitizationHom

/-! ### The minimal unitization $C^*$-category and canonical essential ideal -/

/-- Minimal unitization `A.minimalUnitization` of a $C^*$-category `A`: adjoins a unit via
`Unitization ℂ (A.Hom x x)` at each object `x` whose endomorphism algebra is non-unital, leaving
already-unital diagonal hom-spaces and all off-diagonal hom-spaces unchanged. -/
@[instance_reducible]
noncomputable def minimalUnitization : CStarCategory.{u, v} where
  Obj := A.Obj
  Hom x y := MinimalUnitizationHom A x y
  comp := MinimalUnitizationHom.compHom
  comp_assoc := MinimalUnitizationHom.compHom_assoc
  add_comp f₁ f₂ g := MinimalUnitizationHom.ext (add_mul _ _ _) (by
    classical
    dsimp only [MinimalUnitizationHom.compHom, MinimalUnitizationHom.fst_add,
      MinimalUnitizationHom.snd_add]
    split_ifs <;> subst_vars <;> simp only [A.add_comp, add_smul, smul_add, add_zero] <;> abel)
  comp_add f g₁ g₂ := MinimalUnitizationHom.ext (mul_add _ _ _) (by
    classical
    dsimp only [MinimalUnitizationHom.compHom, MinimalUnitizationHom.fst_add,
      MinimalUnitizationHom.snd_add]
    split_ifs <;> subst_vars <;> simp only [A.comp_add, add_smul, smul_add, add_zero] <;> abel)
  smul_comp c f g := MinimalUnitizationHom.ext (mul_assoc _ _ _) (by
    classical
    dsimp only [MinimalUnitizationHom.compHom, MinimalUnitizationHom.fst_smul,
      MinimalUnitizationHom.snd_smul]
    split_ifs <;> subst_vars <;> simp only [A.smul_comp, smul_add, smul_smul, mul_comm, smul_zero])
  comp_smul c f g := MinimalUnitizationHom.ext (mul_left_comm _ _ _) (by
    classical
    dsimp only [MinimalUnitizationHom.compHom, MinimalUnitizationHom.fst_smul,
      MinimalUnitizationHom.snd_smul]
    split_ifs <;> subst_vars <;> simp [A.comp_smul, smul_add, smul_smul, mul_comm])
  norm_comp_le := MinimalUnitizationHom.norm_compHom_le
  starHom := MinimalUnitizationHom.starMap
  starHom_involutive f := by ext <;> simp
  starHom_add f g := by ext <;> simp
  starHom_smul c f := by ext <;> simp
  starHom_comp {x y z} f g := MinimalUnitizationHom.ext (star_mul _ _) (by
    classical
    dsimp only [MinimalUnitizationHom.compHom, MinimalUnitizationHom.starMap_snd,
      MinimalUnitizationHom.starMap_fst]
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy hyz; simp only [dite_true, A.starHom_add, A.starHom_comp, A.starHom_smul]; abel
    · subst hxy; simp [hyz, Ne.symm hyz]
    · subst hyz; simp [hxy, Ne.symm hxy]
    · simp [hxy, hyz, Ne.symm hxy, Ne.symm hyz])
  norm_star_comp_self {x y} a := by
    classical
    by_cases hxy : x = y
    · rcases hxy with rfl
      simpa [MinimalUnitizationHom.norm_diag, MinimalUnitizationHom.toUnitization_compHom,
        MinimalUnitizationHom.toUnitization_starMap, sq] using
        (CStarRing.norm_star_mul_self (x := MinimalUnitizationHom.toUnitization a))
    · have ha_fst : a.fst = 0 := a.fst_eq_zero_of_ne hxy
      rw [MinimalUnitizationHom.norm_eq_norm_snd_of_fst_eq_zero (by simp [ha_fst]),
        MinimalUnitizationHom.norm_of_ne hxy]
      simp [MinimalUnitizationHom.compHom, hxy, Ne.symm hxy, ha_fst, A.norm_star_comp_self]
  exists_star_comp_self {x y} a := by
    classical
    by_cases hxy : x = y
    · rcases hxy with rfl; exact ⟨a, rfl⟩
    · obtain ⟨b, hb⟩ := A.exists_star_comp_self a.snd
      have ha_fst : a.fst = 0 := a.fst_eq_zero_of_ne hxy
      exact ⟨⟨0, b, fun _ ↦ rfl⟩, by
        ext <;> simp [MinimalUnitizationHom.compHom, hxy, Ne.symm hxy, ha_fst, hb]⟩

@[simp, grind =] lemma minimalUnitization_obj : A.minimalUnitization.Obj = A.Obj := rfl
lemma minimalUnitization_hom (x y : A.Obj) :
    A.minimalUnitization.Hom x y = MinimalUnitizationHom A x y := rfl
@[simp, grind =] lemma minimalUnitization_zero_fst (x y : A.Obj) :
    (0 : A.minimalUnitization.Hom x y).fst = 0 := rfl
@[simp, grind =] lemma minimalUnitization_zero_snd (x y : A.Obj) :
    (0 : A.minimalUnitization.Hom x y).snd = 0 := rfl
@[simp, grind =] lemma minimalUnitization_add_fst {x y : A.Obj}
    (f g : A.minimalUnitization.Hom x y) : (f + g).fst = f.fst + g.fst := rfl
@[simp, grind =] lemma minimalUnitization_add_snd {x y : A.Obj}
    (f g : A.minimalUnitization.Hom x y) : (f + g).snd = f.snd + g.snd := rfl
@[simp, grind =] lemma minimalUnitization_neg_fst {x y : A.Obj}
    (f : A.minimalUnitization.Hom x y) : (-f).fst = -f.fst := rfl
@[simp, grind =] lemma minimalUnitization_neg_snd {x y : A.Obj}
    (f : A.minimalUnitization.Hom x y) : (-f).snd = -f.snd := rfl
@[simp, grind =] lemma minimalUnitization_sub_fst {x y : A.Obj}
    (f g : A.minimalUnitization.Hom x y) : (f - g).fst = f.fst - g.fst := rfl
@[simp, grind =] lemma minimalUnitization_sub_snd {x y : A.Obj}
    (f g : A.minimalUnitization.Hom x y) : (f - g).snd = f.snd - g.snd := rfl
@[simp, grind =] lemma minimalUnitization_smul_fst {x y : A.Obj} (c : ℂ)
    (f : A.minimalUnitization.Hom x y) : (c • f).fst = c * f.fst := rfl
@[simp, grind =] lemma minimalUnitization_smul_snd {x y : A.Obj} (c : ℂ)
    (f : A.minimalUnitization.Hom x y) : (c • f).snd = c • f.snd := rfl
@[simp, grind =] lemma minimalUnitization_comp_fst {x y z : A.Obj}
    (g : A.minimalUnitization.Hom y z) (f : A.minimalUnitization.Hom x y) :
    (A.minimalUnitization.comp g f).fst = g.fst * f.fst := rfl

/-- Morphism component of composition on a diagonal hom-space of `A.minimalUnitization`. -/
@[simp, grind =] lemma minimalUnitization_comp_snd_diag {x : A.Obj}
    (g f : A.minimalUnitization.Hom x x) :
    (A.minimalUnitization.comp g f).snd = A.comp g.snd f.snd + g.fst • f.snd + f.fst • g.snd := by
  classical simp [minimalUnitization, MinimalUnitizationHom.compHom]

/-- Morphism component of composition in `A.minimalUnitization` with a diagonal morphism on the
left (`x ≠ y`). -/
theorem minimalUnitization_comp_snd_of_ne_left {x y : A.Obj} (h : x ≠ y)
    (g : A.minimalUnitization.Hom y y) (f : A.minimalUnitization.Hom x y) :
    (A.minimalUnitization.comp g f).snd = A.comp g.snd f.snd + g.fst • f.snd := by
  classical simp [minimalUnitization, MinimalUnitizationHom.compHom, h]

/-- Morphism component of composition in `A.minimalUnitization` with a diagonal morphism on the
right (`x ≠ y`). -/
theorem minimalUnitization_comp_snd_of_ne_right {x y : A.Obj} (h : x ≠ y)
    (g : A.minimalUnitization.Hom x y) (f : A.minimalUnitization.Hom x x) :
    (A.minimalUnitization.comp g f).snd = A.comp g.snd f.snd + f.fst • g.snd := by
  classical simp [minimalUnitization, MinimalUnitizationHom.compHom, h]

/-- Morphism component of composition of two off-diagonal morphisms in `A.minimalUnitization`. -/
theorem minimalUnitization_comp_snd_of_ne {x y z : A.Obj} (hxy : x ≠ y) (hyz : y ≠ z)
    (g : A.minimalUnitization.Hom y z) (f : A.minimalUnitization.Hom x y) :
    (A.minimalUnitization.comp g f).snd = A.comp g.snd f.snd := by
  classical simp [minimalUnitization, MinimalUnitizationHom.compHom, hxy, hyz]

@[simp, grind =] lemma minimalUnitization_starHom_fst {x y : A.Obj}
    (f : A.minimalUnitization.Hom x y) : (A.minimalUnitization.starHom f).fst = star f.fst := rfl
@[simp, grind =] lemma minimalUnitization_starHom_snd {x y : A.Obj}
    (f : A.minimalUnitization.Hom x y) : (A.minimalUnitization.starHom f).snd = A.starHom f.snd :=
  rfl

/-- Canonical identity morphisms making `A.minimalUnitization` a unital $C^*$-category. -/
noncomputable instance instHasIdentitiesMinimalUnitization :
    A.minimalUnitization.HasIdentities where
  idObj x := MinimalUnitizationHom.idHom A x
  idObj_comp f := MinimalUnitizationHom.idHom_comp f
  comp_idObj f := MinimalUnitizationHom.comp_idHom f

/-- The minimal unitization `A.minimalUnitization` of any $C^*$-category `A` is unital. -/
theorem minimalUnitization_isUnital : A.minimalUnitization.IsUnital :=
  A.minimalUnitization.isUnital_of_hasIdentities

/-- Canonical faithful isometric inclusion $C^*$-functor `A → A.minimalUnitization`. -/
@[instance_reducible]
noncomputable def toMinimalUnitization : CStarFunctor A A.minimalUnitization where
  obj x := x
  map f := ⟨0, f, fun _ ↦ rfl⟩
  map_add _ _ := MinimalUnitizationHom.ext (add_zero 0).symm rfl
  map_smul _ _ := MinimalUnitizationHom.ext (mul_zero _).symm rfl
  map_comp _ _ := MinimalUnitizationHom.ext (mul_zero 0).symm (by
    classical
    dsimp only [minimalUnitization, MinimalUnitizationHom.compHom]
    split_ifs <;> subst_vars <;> simp)
  map_starHom _ := MinimalUnitizationHom.ext (star_zero ℂ).symm rfl

@[simp, grind =] lemma toMinimalUnitization_obj (x : A.Obj) :
    A.toMinimalUnitization.obj x = x := rfl
@[simp, grind =] lemma toMinimalUnitization_map_fst {x y : A.Obj} (f : A.Hom x y) :
    (A.toMinimalUnitization.map f).fst = 0 := rfl
@[simp, grind =] lemma toMinimalUnitization_map_snd {x y : A.Obj} (f : A.Hom x y) :
    (A.toMinimalUnitization.map f).snd = f := rfl

/-- At a non-unital object `x`, `idObj x` in `A.minimalUnitization` is the scalar unit `(1, 0)`. -/
theorem minimalUnitization_idObj_of_not_hasEndUnit {x : A.Obj} (hx : ¬ A.HasEndUnit x) :
    A.minimalUnitization.idObj x = ⟨1, 0, fun h ↦ absurd ⟨rfl, hx⟩ h⟩ := by
  classical
  change MinimalUnitizationHom.idHom A x = _
  simp only [MinimalUnitizationHom.idHom, hx, dite_false]

@[grind =] lemma minimalUnitization_idObj_fst_of_not_hasEndUnit {x : A.Obj}
    (hx : ¬ A.HasEndUnit x) : (A.minimalUnitization.idObj x).fst = 1 := by
  rw [A.minimalUnitization_idObj_of_not_hasEndUnit hx]

@[grind =] lemma minimalUnitization_idObj_snd_of_not_hasEndUnit {x : A.Obj}
    (hx : ¬ A.HasEndUnit x) : (A.minimalUnitization.idObj x).snd = 0 := by
  rw [A.minimalUnitization_idObj_of_not_hasEndUnit hx]

/-- At an object `x` with two-sided endomorphism unit `e`, `idObj x` in `A.minimalUnitization` is
`A.toMinimalUnitization.map e`. -/
theorem minimalUnitization_idObj_of_hasEndUnit {x : A.Obj} {e : A.Hom x x}
    (hl : ∀ f : A.Hom x x, A.comp e f = f) (hr : ∀ f : A.Hom x x, A.comp f e = f) :
    A.minimalUnitization.idObj x = A.toMinimalUnitization.map e := by
  have hx : A.HasEndUnit x := ⟨e, hl, hr⟩
  have heq : Classical.choose hx = e := A.endUnit_unique (Classical.choose_spec hx).1 hr
  classical
  change MinimalUnitizationHom.idHom A x = _
  simp only [MinimalUnitizationHom.idHom, hx, dite_true]
  exact MinimalUnitizationHom.ext rfl heq

@[simp, grind =] lemma minimalUnitization_idObj_of_hasIdentities [A.HasIdentities] (x : A.Obj) :
    A.minimalUnitization.idObj x = A.toMinimalUnitization.map (A.idObj x) :=
  A.minimalUnitization_idObj_of_hasEndUnit (fun f ↦ A.idObj_comp f) (fun f ↦ A.comp_idObj f)

/-- When `A` is unital, the canonical inclusion `A.toMinimalUnitization` is a unital functor. -/
theorem toMinimalUnitization_isUnital [A.HasIdentities] : A.toMinimalUnitization.IsUnitalFunctor :=
  fun x ↦ (A.minimalUnitization_idObj_of_hasIdentities x).symm

/-- Every diagonal morphism in `A.minimalUnitization` decomposes canonically into its `A`-component
plus its scalar multiple of `idObj x`. -/
theorem minimalUnitization_eq_toMinimalUnitization_add_smul_idObj {x : A.Obj}
    (g : A.minimalUnitization.Hom x x) :
    g = A.toMinimalUnitization.map g.snd + g.fst • A.minimalUnitization.idObj x := by
  by_cases hx : A.HasEndUnit x
  · have hg0 : g.fst = 0 := g.fst_eq_zero_of_hasEndUnit hx
    rw [hg0, zero_smul, add_zero]
    exact MinimalUnitizationHom.ext hg0 rfl
  · rw [A.minimalUnitization_idObj_of_not_hasEndUnit hx]
    exact MinimalUnitizationHom.ext (by simp) (by simp)

/-- Every off-diagonal morphism in `A.minimalUnitization` comes from `A.toMinimalUnitization`. -/
theorem minimalUnitization_eq_toMinimalUnitization_of_ne {x y : A.Obj} (h : x ≠ y)
    (g : A.minimalUnitization.Hom x y) : g = A.toMinimalUnitization.map g.snd :=
  MinimalUnitizationHom.ext (g.fst_eq_zero_of_ne h) rfl

/-- At an object with a local endomorphism unit, every diagonal morphism in `A.minimalUnitization`
comes from `A.toMinimalUnitization`. -/
theorem minimalUnitization_eq_toMinimalUnitization_of_hasEndUnit {x : A.Obj} (hx : A.HasEndUnit x)
    (g : A.minimalUnitization.Hom x x) : g = A.toMinimalUnitization.map g.snd :=
  MinimalUnitizationHom.ext (g.fst_eq_zero_of_hasEndUnit hx) rfl

/-- The canonical inclusion `toMinimalUnitization : A → A.minimalUnitization` is faithful. -/
theorem toMinimalUnitization_isFaithful : A.toMinimalUnitization.IsFaithful := by
  rw [_root_.CStarFunctor.isFaithful_iff]
  exact fun _ _ _ _ h ↦ congrArg MinimalUnitizationHom.snd h

@[simp, grind =] lemma toMinimalUnitization_map_inj {x y : A.Obj} {f g : A.Hom x y} :
    A.toMinimalUnitization.map f = A.toMinimalUnitization.map g ↔ f = g :=
  (@A.toMinimalUnitization_isFaithful x y).eq_iff

@[simp, grind =] lemma toMinimalUnitization_map_eq_zero_iff {x y : A.Obj} {f : A.Hom x y} :
    A.toMinimalUnitization.map f = 0 ↔ f = 0 := by
  rw [← A.toMinimalUnitization.map_zero, A.toMinimalUnitization_map_inj]

/-- The canonical inclusion `toMinimalUnitization : A → A.minimalUnitization` preserves norms. -/
@[simp, grind =] theorem toMinimalUnitization_norm_map {x y : A.Obj} (f : A.Hom x y) :
    ‖A.toMinimalUnitization.map f‖ = ‖f‖ :=
  A.toMinimalUnitization.norm_map_eq_of_faithful A.toMinimalUnitization_isFaithful f

/-- The canonical inclusion `toMinimalUnitization` is an isometry on every morphism space. -/
theorem toMinimalUnitization_isometry (x y : A.Obj) :
    Isometry (@A.toMinimalUnitization.map x y) :=
  A.toMinimalUnitization.isometry_map_of_faithful A.toMinimalUnitization_isFaithful x y

/-- Explicit formula for right composition of an `A`-morphism with a diagonal morphism in
`A.minimalUnitization`: `(map f) ∘ u = map (f ∘ u.snd + u.fst • f)`. -/
theorem comp_toMinimalUnitization_right {x y : A.Obj} (f : A.Hom x y)
    (u : A.minimalUnitization.Hom x x) :
    A.minimalUnitization.comp (A.toMinimalUnitization.map f) u =
      A.toMinimalUnitization.map (A.comp f u.snd + u.fst • f) := by
  refine MinimalUnitizationHom.ext (zero_mul u.fst) ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · exact A.minimalUnitization_comp_snd_of_ne_right hxy _ u

/-- Explicit formula for left composition of a diagonal morphism in `A.minimalUnitization` with an
`A`-morphism: `u ∘ (map g) = map (u.snd ∘ g + u.fst • g)`. -/
theorem comp_toMinimalUnitization_left {w x : A.Obj} (u : A.minimalUnitization.Hom x x)
    (g : A.Hom w x) :
    A.minimalUnitization.comp u (A.toMinimalUnitization.map g) =
      A.toMinimalUnitization.map (A.comp u.snd g + u.fst • g) := by
  refine MinimalUnitizationHom.ext (mul_zero u.fst) ?_
  by_cases hwx : w = x
  · subst hwx; simp
  · exact A.minimalUnitization_comp_snd_of_ne_left hwx u _

/-- Left ideal absorption of `A` inside `A.minimalUnitization`. -/
theorem toMinimalUnitization_ideal_left {x y z : A.Obj}
    (g : A.minimalUnitization.Hom y z) (a : A.Hom x y) :
    ∃ c : A.Hom x z,
      A.minimalUnitization.comp g (A.toMinimalUnitization.map a) = A.toMinimalUnitization.map c :=
  ⟨(A.minimalUnitization.comp g (A.toMinimalUnitization.map a)).snd,
    MinimalUnitizationHom.ext (mul_zero g.fst) rfl⟩

/-- Right ideal absorption of `A` inside `A.minimalUnitization`. -/
theorem toMinimalUnitization_ideal_right {x y z : A.Obj}
    (a : A.Hom y z) (f : A.minimalUnitization.Hom x y) :
    ∃ c : A.Hom x z,
      A.minimalUnitization.comp (A.toMinimalUnitization.map a) f = A.toMinimalUnitization.map c :=
  ⟨(A.minimalUnitization.comp (A.toMinimalUnitization.map a) f).snd,
    MinimalUnitizationHom.ext (zero_mul f.fst) rfl⟩

/-- Essentiality of `A` inside `A.minimalUnitization`: any morphism in `A.minimalUnitization` that
annihilates `A` on the right is zero. -/
theorem toMinimalUnitization_essential {x y : A.Obj} (g : A.minimalUnitization.Hom x y)
    (h : ∀ {w : A.Obj} (b : A.Hom w x),
      A.minimalUnitization.comp g (A.toMinimalUnitization.map b) = 0) : g = 0 := by
  have hg_fst : g.fst = 0 := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      by_cases hx : A.HasEndUnit x
      · exact g.fst_eq_zero_of_hasEndUnit hx
      · have hzero : ∀ b : A.Hom x x, A.comp g.snd b + g.fst • b = 0 := fun b ↦ by
          have hb := congrArg MinimalUnitizationHom.snd (h b)
          rwa [A.comp_toMinimalUnitization_left, A.toMinimalUnitization_map_snd] at hb
        by_contra hne
        let e : A.Hom x x := (-g.fst⁻¹) • g.snd
        have hl : ∀ b : A.Hom x x, A.comp e b = b := fun b ↦ by
          have hb := congrArg (fun z : A.Hom x x ↦ (-g.fst⁻¹) • z) (hzero b)
          simp only [smul_add, smul_zero, smul_smul, neg_mul, inv_mul_cancel₀ hne,
            neg_one_smul] at hb
          exact eq_of_sub_eq_zero (by simpa [e, A.smul_comp, sub_eq_add_neg] using hb)
        have hr : ∀ b : A.Hom x x, A.comp b e = b := fun b ↦ by
          have hb := congrArg A.starHom (hl (A.starHom b))
          rw [A.starHom_comp, A.starHom_involutive] at hb
          have he_sa : A.starHom e = e := by
            calc A.starHom e = A.comp e (A.starHom e) := (hl _).symm
              _ = A.starHom (A.comp e (A.starHom e)) := by rw [A.starHom_comp, A.starHom_involutive]
              _ = A.starHom (A.starHom e) := by rw [hl]
              _ = e := A.starHom_involutive e
          rwa [he_sa] at hb
        exact hx ⟨e, hl, hr⟩
    · exact g.fst_eq_zero_of_ne hxy
  have hmul : A.comp g.snd (A.starHom g.snd) = 0 := by
    have h0 := congrArg MinimalUnitizationHom.snd (h (A.starHom g.snd))
    change (MinimalUnitizationHom.compHom g ⟨0, A.starHom g.snd, fun _ ↦ rfl⟩).snd = 0 at h0
    by_cases hxy : x = y
    · rcases hxy with rfl; simpa [MinimalUnitizationHom.compHom, hg_fst] using h0
    · simpa [MinimalUnitizationHom.compHom, hxy, Ne.symm hxy, hg_fst] using h0
  exact MinimalUnitizationHom.ext hg_fst (A.comp_star_self_eq_zero_iff.mp hmul)

/-- Bundled two-sided $C^*$-ideal in `A.minimalUnitization` representing `A`, with morphism
subspaces `{ g : MinimalUnitizationHom A x y | g.fst = 0 }`. -/
noncomputable def minimalUnitizationIdeal : CStarIdeal A.minimalUnitization where
  hom x y :=
    { carrier := { g : MinimalUnitizationHom A x y | g.fst = 0 }
      zero_mem' := rfl
      add_mem' {f g} hf hg := by change f.fst + g.fst = 0; rw [hf, hg, add_zero]
      smul_mem' c {_} hf := mul_eq_zero_of_right c hf }
  isClosed_hom x y :=
    isClosed_eq (MinimalUnitizationHom.continuous_fst (A := A) x y) continuous_const
  comp_mem_left := fun {_ _ _} f {_} hg ↦ mul_eq_zero_of_right f.fst hg
  comp_mem_right := fun {_ _ _} {_} h hg ↦ mul_eq_zero_of_left hg h.fst
  starHom_mem := fun {_ _ _} hf ↦ star_eq_zero.mpr hf

lemma minimalUnitizationIdeal_hom_coe (x y : A.Obj) :
    (A.minimalUnitizationIdeal.hom x y : Set (MinimalUnitizationHom A x y)) =
      { g : MinimalUnitizationHom A x y | g.fst = 0 } := rfl

@[simp, grind =] lemma mem_minimalUnitizationIdeal_hom {x y : A.Obj}
    {g : A.minimalUnitization.Hom x y} :
    g ∈ A.minimalUnitizationIdeal.hom x y ↔ g.fst = 0 := Iff.rfl

lemma toMinimalUnitization_map_mem_minimalUnitizationIdeal {x y : A.Obj} (f : A.Hom x y) :
    A.toMinimalUnitization.map f ∈ A.minimalUnitizationIdeal.hom x y := rfl

/-- A morphism of `A.minimalUnitization` lies in `A.minimalUnitizationIdeal` iff it is in the image
of `A.toMinimalUnitization`. -/
theorem mem_minimalUnitizationIdeal_iff_exists {x y : A.Obj}
    {g : A.minimalUnitization.Hom x y} :
    g ∈ A.minimalUnitizationIdeal.hom x y ↔
      ∃ f : A.Hom x y, A.toMinimalUnitization.map f = g :=
  ⟨fun hg ↦ ⟨g.snd, MinimalUnitizationHom.ext hg.symm rfl⟩, fun ⟨_, hf⟩ ↦ hf ▸ rfl⟩

/-- Each morphism subspace of `A.minimalUnitizationIdeal` equals the range of
`A.toMinimalUnitization.map`. -/
theorem minimalUnitizationIdeal_hom_eq_range (x y : A.Obj) :
    (A.minimalUnitizationIdeal.hom x y : Set (A.minimalUnitization.Hom x y)) =
      Set.range (@A.toMinimalUnitization.map x y) :=
  Set.ext fun _ ↦ A.mem_minimalUnitizationIdeal_iff_exists

/-- `A.minimalUnitizationIdeal` is an essential $C^*$-ideal of `A.minimalUnitization`. -/
theorem minimalUnitizationIdeal_isEssential : A.minimalUnitizationIdeal.IsEssential :=
  fun _ _ g hg ↦ A.toMinimalUnitization_essential g fun {w} b ↦
    hg w (A.toMinimalUnitization.map b) rfl

/-- `A.minimalUnitizationIdeal` equals `⊤` if and only if `A` is already unital. -/
theorem minimalUnitizationIdeal_eq_top_iff : A.minimalUnitizationIdeal = ⊤ ↔ A.IsUnital := by
  rw [A.isUnital_iff_forall_hasEndUnit]
  refine ⟨fun htop x ↦ by_contra fun hx ↦ ?_, fun hA ↦ ?_⟩
  · have hmem : A.minimalUnitization.idObj x ∈ A.minimalUnitizationIdeal.hom x x := by
      rw [htop]; trivial
    rw [mem_minimalUnitizationIdeal_hom, A.minimalUnitization_idObj_fst_of_not_hasEndUnit hx]
      at hmem
    exact one_ne_zero hmem
  · refine CStarIdeal.ext <| funext₂ fun x y ↦ Submodule.ext fun g ↦ ?_
    simp only [CStarIdeal.top_hom, Submodule.mem_top, iff_true, mem_minimalUnitizationIdeal_hom]
    by_cases hxy : x = y
    · rcases hxy with rfl; exact g.fst_eq_zero_of_hasEndUnit (hA x)
    · exact MinimalUnitizationHom.fst_eq_zero_of_ne (A := A) hxy g

/-! ### Explicit hom-space equivalences -/

/-- When `A.Hom x x` is non-unital, `A.minimalUnitization.Hom x x` is $*$-isomorphic to
`Unitization ℂ (A.Hom x x)`. -/
noncomputable def minimalUnitizationUnitizationEquiv {x : A.Obj} (hx : ¬ A.HasEndUnit x) :
    A.minimalUnitization.Hom x x ≃⋆ₐ[ℂ] Unitization ℂ (A.Hom x x) where
  toFun := MinimalUnitizationHom.toUnitization
  invFun u := ⟨u.fst, u.snd, fun h ↦ absurd ⟨rfl, hx⟩ h⟩
  left_inv f := MinimalUnitizationHom.ext (MinimalUnitizationHom.toUnitization_fst f)
    (MinimalUnitizationHom.toUnitization_snd f)
  right_inv u := Unitization.inl_fst_add_inr_snd_eq u
  map_mul' := MinimalUnitizationHom.toUnitization_compHom
  map_add' := MinimalUnitizationHom.toUnitization_add
  map_smul' := MinimalUnitizationHom.toUnitization_smul
  map_star' := MinimalUnitizationHom.toUnitization_starMap

@[simp, grind =] lemma minimalUnitizationUnitizationEquiv_apply {x : A.Obj} (hx : ¬ A.HasEndUnit x)
    (f : A.minimalUnitization.Hom x x) :
    A.minimalUnitizationUnitizationEquiv hx f = f.toUnitization := rfl
@[simp, grind =] lemma minimalUnitizationUnitizationEquiv_symm_apply_fst {x : A.Obj}
    (hx : ¬ A.HasEndUnit x) (u : Unitization ℂ (A.Hom x x)) :
    ((A.minimalUnitizationUnitizationEquiv hx).symm u).fst = u.fst := rfl
@[simp, grind =] lemma minimalUnitizationUnitizationEquiv_symm_apply_snd {x : A.Obj}
    (hx : ¬ A.HasEndUnit x) (u : Unitization ℂ (A.Hom x x)) :
    ((A.minimalUnitizationUnitizationEquiv hx).symm u).snd = u.snd := rfl

/-- `minimalUnitizationUnitizationEquiv` is norm-preserving. -/
theorem norm_minimalUnitizationUnitizationEquiv {x : A.Obj} (hx : ¬ A.HasEndUnit x)
    (f : A.minimalUnitization.Hom x x) :
    ‖A.minimalUnitizationUnitizationEquiv hx f‖ = ‖f‖ :=
  (MinimalUnitizationHom.norm_diag f).symm

/-- Off-diagonal hom-spaces of `A.minimalUnitization` are linearly isometric to `A.Hom x y`. -/
noncomputable def minimalUnitizationHomEquivOfNe {x y : A.Obj} (h : x ≠ y) :
    A.minimalUnitization.Hom x y ≃ₗᵢ[ℂ] A.Hom x y where
  toFun f := f.snd
  invFun a := ⟨0, a, fun _ ↦ rfl⟩
  left_inv f := MinimalUnitizationHom.ext (f.fst_eq_zero_of_ne h).symm rfl
  right_inv _ := rfl
  map_add' _ := fun _ ↦ rfl
  map_smul' _ := fun _ ↦ rfl
  norm_map' f := (MinimalUnitizationHom.norm_of_ne h f).symm

@[simp, grind =] lemma minimalUnitizationHomEquivOfNe_apply {x y : A.Obj} (h : x ≠ y)
    (f : A.minimalUnitization.Hom x y) : A.minimalUnitizationHomEquivOfNe h f = f.snd := rfl
@[simp, grind =] lemma minimalUnitizationHomEquivOfNe_symm_apply {x y : A.Obj} (h : x ≠ y)
    (a : A.Hom x y) : (A.minimalUnitizationHomEquivOfNe h).symm a = A.toMinimalUnitization.map a :=
  rfl

/-- Already-unital diagonal hom-spaces of `A.minimalUnitization` are linearly isometric to
`A.Hom x x`. -/
noncomputable def minimalUnitizationHomEquivOfHasEndUnit {x : A.Obj} (hx : A.HasEndUnit x) :
    A.minimalUnitization.Hom x x ≃ₗᵢ[ℂ] A.Hom x x where
  toFun f := f.snd
  invFun a := ⟨0, a, fun _ ↦ rfl⟩
  left_inv f := MinimalUnitizationHom.ext (f.fst_eq_zero_of_hasEndUnit hx).symm rfl
  right_inv _ := rfl
  map_add' _ := fun _ ↦ rfl
  map_smul' _ := fun _ ↦ rfl
  norm_map' f :=
    (MinimalUnitizationHom.norm_eq_norm_snd_of_fst_eq_zero (f.fst_eq_zero_of_hasEndUnit hx)).symm

@[simp, grind =] lemma minimalUnitizationHomEquivOfHasEndUnit_apply {x : A.Obj}
    (hx : A.HasEndUnit x) (f : A.minimalUnitization.Hom x x) :
    A.minimalUnitizationHomEquivOfHasEndUnit hx f = f.snd := rfl
@[simp, grind =] lemma minimalUnitizationHomEquivOfHasEndUnit_symm_apply {x : A.Obj}
    (hx : A.HasEndUnit x) (a : A.Hom x x) :
    (A.minimalUnitizationHomEquivOfHasEndUnit hx).symm a = A.toMinimalUnitization.map a := rfl

end MinimalUnitization

end CStarCategory

/-! ### Universal functorial extension to unital $C^*$-categories -/

namespace CStarFunctor

section LiftMinimalUnitization

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} [B.HasIdentities]

/-- Underlying morphism map of `CStarFunctor.liftMinimalUnitization`. -/
noncomputable def liftMinimalUnitizationMap (F : CStarFunctor A B) {x y : A.Obj}
    (g : CStarCategory.MinimalUnitizationHom A x y) : B.Hom (F.obj x) (F.obj y) := by
  classical
  exact F.map g.snd + if h : x = y then h ▸ (g.fst • B.idObj (F.obj x)) else 0

private lemma liftMinimalUnitizationMap_diag (F : CStarFunctor A B) {x : A.Obj}
    (g : CStarCategory.MinimalUnitizationHom A x x) :
    F.liftMinimalUnitizationMap g = F.map g.snd + g.fst • B.idObj (F.obj x) := by
  classical simp [liftMinimalUnitizationMap]

private lemma liftMinimalUnitizationMap_of_ne (F : CStarFunctor A B) {x y : A.Obj} (h : x ≠ y)
    (g : CStarCategory.MinimalUnitizationHom A x y) :
    F.liftMinimalUnitizationMap g = F.map g.snd := by
  classical simp [liftMinimalUnitizationMap, h]

private lemma liftMinimalUnitizationMap_comp (F : CStarFunctor A B) {x y z : A.Obj}
    (g : CStarCategory.MinimalUnitizationHom A y z)
    (f : CStarCategory.MinimalUnitizationHom A x y) :
    F.liftMinimalUnitizationMap (CStarCategory.MinimalUnitizationHom.compHom g f) =
      B.comp (F.liftMinimalUnitizationMap g) (F.liftMinimalUnitizationMap f) := by
  by_cases hxy : x = y <;> by_cases hyz : y = z
  · rcases hxy with rfl; rcases hyz with rfl
    simp only [liftMinimalUnitizationMap_diag, CStarCategory.MinimalUnitizationHom.compHom,
      dite_eq_left, F.map_add, F.map_smul, F.map_comp, B.add_comp, B.comp_add, B.smul_comp,
      B.comp_smul, B.idObj_comp, B.comp_idObj, smul_smul]; abel
  · rcases hxy with rfl
    rw [liftMinimalUnitizationMap_of_ne F hyz, liftMinimalUnitizationMap_of_ne F hyz,
      liftMinimalUnitizationMap_diag]
    simp [CStarCategory.MinimalUnitizationHom.compHom, hyz, F.map_add, F.map_smul, F.map_comp,
      B.comp_add, B.comp_smul, B.comp_idObj]
  · rcases hyz with rfl
    rw [liftMinimalUnitizationMap_of_ne F hxy, liftMinimalUnitizationMap_of_ne F hxy,
      liftMinimalUnitizationMap_diag]
    simp [CStarCategory.MinimalUnitizationHom.compHom, hxy, F.map_add, F.map_smul, F.map_comp,
      B.add_comp, B.smul_comp, B.idObj_comp]
  · have hf0 := CStarCategory.MinimalUnitizationHom.fst_eq_zero_of_ne hxy f
    have hg0 := CStarCategory.MinimalUnitizationHom.fst_eq_zero_of_ne hyz g
    rw [liftMinimalUnitizationMap_of_ne F hyz, liftMinimalUnitizationMap_of_ne F hxy]
    by_cases hxz : x = z
    · rcases hxz with rfl
      rw [liftMinimalUnitizationMap_diag]
      simp [CStarCategory.MinimalUnitizationHom.compHom, hxy, hyz, hf0, hg0, F.map_comp]
    · rw [liftMinimalUnitizationMap_of_ne F hxz]
      simp [CStarCategory.MinimalUnitizationHom.compHom, hxy, hyz, hf0, hg0, F.map_comp]

/-- Universal extension of a $C^*$-functor `F : CStarFunctor A B` into a unital $C^*$-category `B`
to a $C^*$-functor `A.minimalUnitization → B`. It is unital if and only if `F` maps any
pre-existing local endomorphism identity in `A` to the identity morphism in `B`. -/
@[instance_reducible]
noncomputable def liftMinimalUnitization (F : CStarFunctor A B) :
    CStarFunctor A.minimalUnitization B where
  obj := F.obj
  map g := F.liftMinimalUnitizationMap g
  map_add {x y} f g := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      simp only [liftMinimalUnitizationMap_diag, A.minimalUnitization_add_snd,
        A.minimalUnitization_add_fst, F.map_add, add_smul]; abel
    · simp only [liftMinimalUnitizationMap_of_ne F hxy, A.minimalUnitization_add_snd, F.map_add]
  map_smul {x y} c f := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      simp only [liftMinimalUnitizationMap_diag, A.minimalUnitization_smul_snd,
        A.minimalUnitization_smul_fst, F.map_smul, smul_add, smul_smul]
    · simp only [liftMinimalUnitizationMap_of_ne F hxy, A.minimalUnitization_smul_snd, F.map_smul]
  map_comp f g := by exact liftMinimalUnitizationMap_comp F f g
  map_starHom {x y} f := by
    by_cases hxy : x = y
    · rcases hxy with rfl
      simp only [liftMinimalUnitizationMap_diag, A.minimalUnitization_starHom_snd,
        A.minimalUnitization_starHom_fst, F.map_starHom, B.starHom_add, B.starHom_smul,
        B.starHom_idObj]
    · simp only [liftMinimalUnitizationMap_of_ne F hxy,
        liftMinimalUnitizationMap_of_ne F (Ne.symm hxy),
        A.minimalUnitization_starHom_snd, F.map_starHom]

@[simp, grind =] lemma liftMinimalUnitization_obj (F : CStarFunctor A B) (x : A.Obj) :
    F.liftMinimalUnitization.obj x = F.obj x := rfl

/-- Evaluation of `F.liftMinimalUnitization` on diagonal morphisms. -/
theorem liftMinimalUnitization_map_diag (F : CStarFunctor A B) {x : A.Obj}
    (g : A.minimalUnitization.Hom x x) :
    F.liftMinimalUnitization.map g = F.map g.snd + g.fst • B.idObj (F.obj x) :=
  liftMinimalUnitizationMap_diag F g

/-- Evaluation of `F.liftMinimalUnitization` on off-diagonal morphisms. -/
theorem liftMinimalUnitization_map_of_ne (F : CStarFunctor A B) {x y : A.Obj} (h : x ≠ y)
    (g : A.minimalUnitization.Hom x y) : F.liftMinimalUnitization.map g = F.map g.snd :=
  liftMinimalUnitizationMap_of_ne F h g

/-- Evaluation of `F.liftMinimalUnitization` on diagonal morphisms at an already-unital object. -/
theorem liftMinimalUnitization_map_of_hasEndUnit (F : CStarFunctor A B) {x : A.Obj}
    (hx : A.HasEndUnit x) (g : A.minimalUnitization.Hom x x) :
    F.liftMinimalUnitization.map g = F.map g.snd := by
  rw [F.liftMinimalUnitization_map_diag, g.fst_eq_zero_of_hasEndUnit hx, zero_smul, add_zero]

@[simp, grind =] lemma liftMinimalUnitization_map_toMinimalUnitization (F : CStarFunctor A B)
    {x y : A.Obj} (f : A.Hom x y) :
    F.liftMinimalUnitization.map (A.toMinimalUnitization.map f) = F.map f := by
  by_cases hxy : x = y
  · rcases hxy with rfl; rw [F.liftMinimalUnitization_map_diag]; simp
  · rw [F.liftMinimalUnitization_map_of_ne hxy, A.toMinimalUnitization_map_snd]

@[grind =] lemma liftMinimalUnitization_map_idObj_of_not_hasEndUnit (F : CStarFunctor A B)
    {x : A.Obj} (hx : ¬ A.HasEndUnit x) :
    F.liftMinimalUnitization.map (A.minimalUnitization.idObj x) = B.idObj (F.obj x) := by
  rw [F.liftMinimalUnitization_map_diag, A.minimalUnitization_idObj_fst_of_not_hasEndUnit hx,
    A.minimalUnitization_idObj_snd_of_not_hasEndUnit hx, F.map_zero, zero_add, one_smul]

/-- Evaluation of `F.liftMinimalUnitization` on `idObj x` when `x` admits a local unit `e`. -/
theorem liftMinimalUnitization_map_idObj_of_hasEndUnit (F : CStarFunctor A B) {x : A.Obj}
    {e : A.Hom x x} (hl : ∀ f : A.Hom x x, A.comp e f = f)
    (hr : ∀ f : A.Hom x x, A.comp f e = f) :
    F.liftMinimalUnitization.map (A.minimalUnitization.idObj x) = F.map e := by
  rw [A.minimalUnitization_idObj_of_hasEndUnit hl hr,
    F.liftMinimalUnitization_map_toMinimalUnitization]

/-- `F.liftMinimalUnitization` restricts along `A.toMinimalUnitization` to `F`. -/
@[simp, grind =] theorem liftMinimalUnitization_comp (F : CStarFunctor A B) :
    F.liftMinimalUnitization.comp A.toMinimalUnitization = F :=
  CStarFunctor.ext rfl (heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun f ↦
    F.liftMinimalUnitization_map_toMinimalUnitization f)

/-- `F.liftMinimalUnitization` is unital if and only if `F` sends the two-sided endomorphism
identity of every already-unital object of `A` to the identity morphism in `B`. -/
theorem liftMinimalUnitization_isUnital_iff (F : CStarFunctor A B) :
    F.liftMinimalUnitization.IsUnitalFunctor ↔
      ∀ {x : A.Obj} (e : A.Hom x x),
        (∀ f : A.Hom x x, A.comp e f = f) → (∀ f : A.Hom x x, A.comp f e = f) →
          F.map e = B.idObj (F.obj x) := by
  rw [CStarFunctor.isUnitalFunctor_iff]
  refine ⟨fun hun x e hl hr ↦ ?_, fun hF x ↦ ?_⟩
  · rw [← F.liftMinimalUnitization_map_idObj_of_hasEndUnit hl hr]
    exact hun x
  · by_cases hx : A.HasEndUnit x
    · obtain ⟨e, hl, hr⟩ := hx
      rw [F.liftMinimalUnitization_map_idObj_of_hasEndUnit hl hr, hF e hl hr]; rfl
    · exact F.liftMinimalUnitization_map_idObj_of_not_hasEndUnit hx

/-- If `F` maps every pre-existing local endomorphism unit in `A` to the identity morphism in `B`,
then `F.liftMinimalUnitization` is unital. -/
theorem liftMinimalUnitization_isUnital (F : CStarFunctor A B)
    (hF : ∀ {x : A.Obj} (e : A.Hom x x),
      (∀ f : A.Hom x x, A.comp e f = f) → (∀ f : A.Hom x x, A.comp f e = f) →
        F.map e = B.idObj (F.obj x)) :
    F.liftMinimalUnitization.IsUnitalFunctor :=
  F.liftMinimalUnitization_isUnital_iff.mpr hF

/-- When `A` is unital and `F` is a unital functor, `F.liftMinimalUnitization` is unital. -/
theorem liftMinimalUnitization_isUnital_of_isUnitalFunctor [A.HasIdentities] (F : CStarFunctor A B)
    (hF : F.IsUnitalFunctor) : F.liftMinimalUnitization.IsUnitalFunctor :=
  F.liftMinimalUnitization_isUnital fun {x} e hl _ ↦ by
    have he : e = A.idObj x := (A.comp_idObj e).symm.trans (hl (A.idObj x))
    rw [he, hF x]

/-- When every endomorphism algebra `A.Hom x x` is non-unital, `F.liftMinimalUnitization` is
unconditionally unital for every $C^*$-functor `F : A → B`. -/
theorem liftMinimalUnitization_isUnital_of_nonUnital (F : CStarFunctor A B)
    (hA : ∀ x : A.Obj, ¬ A.HasEndUnit x) : F.liftMinimalUnitization.IsUnitalFunctor :=
  F.liftMinimalUnitization_isUnital fun {x} e hl hr ↦ absurd ⟨e, hl, hr⟩ (hA x)

/-- Uniqueness of unital extensions along `A.toMinimalUnitization`: any unital $C^*$-functor
`G : A.minimalUnitization → B` extending `F` equals `F.liftMinimalUnitization`. -/
theorem liftMinimalUnitization_unique (F : CStarFunctor A B)
    {G : CStarFunctor A.minimalUnitization B} (hG_unital : G.IsUnitalFunctor)
    (hG_ext : G.comp A.toMinimalUnitization = F) : G = F.liftMinimalUnitization := by
  subst hG_ext
  refine CStarFunctor.ext rfl (heq_of_eq ?_)
  funext x y g
  by_cases hxy : x = y
  · rcases hxy with rfl
    rw [(G.comp A.toMinimalUnitization).liftMinimalUnitization_map_diag]
    conv_lhs => rw [A.minimalUnitization_eq_toMinimalUnitization_add_smul_idObj g]
    rw [G.map_add, G.map_smul, hG_unital x]; rfl
  · rw [(G.comp A.toMinimalUnitization).liftMinimalUnitization_map_of_ne hxy]
    conv_lhs => rw [A.minimalUnitization_eq_toMinimalUnitization_of_ne hxy g]
    rfl

/-- Extending the canonical inclusion `A.toMinimalUnitization` yields the identity functor on
`A.minimalUnitization`. -/
@[simp, grind =] theorem liftMinimalUnitization_toMinimalUnitization
    (A : CStarCategory.{u₁, v₁}) :
    A.toMinimalUnitization.liftMinimalUnitization = CStarFunctor.id A.minimalUnitization :=
  (A.toMinimalUnitization.liftMinimalUnitization_unique (fun _ ↦ rfl)
    (CStarFunctor.id_comp _)).symm

/-- Naturality of `liftMinimalUnitization` under post-composition by a unital $C^*$-functor. -/
theorem comp_liftMinimalUnitization {C : CStarCategory.{u₃, v₃}} [C.HasIdentities]
    (G : CStarFunctor B C) (hG : G.IsUnitalFunctor) (F : CStarFunctor A B) :
    G.comp F.liftMinimalUnitization = (G.comp F).liftMinimalUnitization := by
  refine CStarFunctor.ext rfl (heq_of_eq ?_)
  funext x y g
  change G.map (F.liftMinimalUnitization.map g) = (G.comp F).liftMinimalUnitization.map g
  by_cases hxy : x = y
  · rcases hxy with rfl
    rw [F.liftMinimalUnitization_map_diag, (G.comp F).liftMinimalUnitization_map_diag,
      G.map_add, G.map_smul, hG (F.obj x)]; rfl
  · rw [F.liftMinimalUnitization_map_of_ne hxy, (G.comp F).liftMinimalUnitization_map_of_ne hxy]
    rfl

/-- Universal property of the minimal unitization: any $C^*$-functor `F : A → B` into a unital
$C^*$-category `B` preserving all pre-existing local endomorphism units extends to a unique unital
$C^*$-functor `A.minimalUnitization → B`. -/
theorem existsUnique_liftMinimalUnitization (F : CStarFunctor A B)
    (hF : ∀ {x : A.Obj} (e : A.Hom x x),
      (∀ f : A.Hom x x, A.comp e f = f) → (∀ f : A.Hom x x, A.comp f e = f) →
        F.map e = B.idObj (F.obj x)) :
    ∃! G : CStarFunctor A.minimalUnitization B,
      G.IsUnitalFunctor ∧ G.comp A.toMinimalUnitization = F :=
  ⟨F.liftMinimalUnitization, ⟨F.liftMinimalUnitization_isUnital hF, F.liftMinimalUnitization_comp⟩,
    fun _ ⟨hGu, hGe⟩ ↦ F.liftMinimalUnitization_unique hGu hGe⟩

end LiftMinimalUnitization

end CStarFunctor

namespace CStarCategory

section UnitalEquiv

variable (A : CStarCategory.{u, v})

/-- When `A` is unital, composing `A.toMinimalUnitization` with
`(CStarFunctor.id A).liftMinimalUnitization` yields the identity functor on
`A.minimalUnitization`. -/
@[simp, grind =] theorem toMinimalUnitization_comp_liftMinimalUnitization_id [A.HasIdentities] :
    A.toMinimalUnitization.comp (CStarFunctor.id A).liftMinimalUnitization =
      CStarFunctor.id A.minimalUnitization := by
  rw [A.toMinimalUnitization.comp_liftMinimalUnitization A.toMinimalUnitization_isUnital,
    CStarFunctor.comp_id, CStarFunctor.liftMinimalUnitization_toMinimalUnitization]

/-- When `A` is already unital, `A` and `A.minimalUnitization` are unitarily equivalent via
`A.toMinimalUnitization` and `(CStarFunctor.id A).liftMinimalUnitization`. -/
noncomputable def minimalUnitizationUnitaryEquiv [A.HasIdentities] :
    A.UnitaryEquivalence A.minimalUnitization where
  functor := A.toMinimalUnitization
  inverse := (CStarFunctor.id A).liftMinimalUnitization
  isUnital_functor := A.toMinimalUnitization_isUnital
  isUnital_inverse := (CStarFunctor.id A).liftMinimalUnitization_isUnital_of_isUnitalFunctor
    (fun _ ↦ rfl)
  unitIso x := UnitaryIso.refl A x
  unitIso_naturality {x y} f := by
    change A.comp (A.idObj y) f =
      A.comp ((CStarFunctor.id A).liftMinimalUnitization.map (A.toMinimalUnitization.map f))
        (A.idObj x)
    simp
  counitIso y := UnitaryIso.refl A.minimalUnitization y
  counitIso_naturality {x y} g := by
    have hg : g = A.toMinimalUnitization.map g.snd := by
      by_cases hxy : x = y
      · subst hxy
        exact A.minimalUnitization_eq_toMinimalUnitization_of_hasEndUnit
          (A.hasEndUnit_of_hasIdentities x) g
      · exact A.minimalUnitization_eq_toMinimalUnitization_of_ne hxy g
    have hmap :
        A.toMinimalUnitization.map ((CStarFunctor.id A).liftMinimalUnitization.map g) = g :=
      MinimalUnitizationHom.ext (congrArg MinimalUnitizationHom.fst hg).symm (by
        change (CStarFunctor.id A).liftMinimalUnitization.map g = g.snd
        conv_lhs => rw [hg]
        exact (CStarFunctor.id A).liftMinimalUnitization_map_toMinimalUnitization g.snd)
    exact (A.minimalUnitization.idObj_comp _).trans
      (hmap.trans (A.minimalUnitization.comp_idObj g).symm)

@[simp, grind =] lemma minimalUnitizationUnitaryEquiv_functor [A.HasIdentities] :
    A.minimalUnitizationUnitaryEquiv.functor = A.toMinimalUnitization := rfl
@[simp, grind =] lemma minimalUnitizationUnitaryEquiv_inverse [A.HasIdentities] :
    A.minimalUnitizationUnitaryEquiv.inverse = (CStarFunctor.id A).liftMinimalUnitization := rfl

/-- Canonical unital $C^*$-isomorphism `A.op.minimalUnitization → A.minimalUnitization.op`. -/
@[instance_reducible]
noncomputable def opMinimalUnitizationFunctor :
    CStarFunctor A.op.minimalUnitization A.minimalUnitization.op where
  obj x := x
  map f :=
    ⟨f.fst, f.snd, fun h ↦ f.fst_eq_zero fun ⟨hxy, hnu⟩ ↦ by
      cases hxy; exact h ⟨rfl, mt (A.hasEndUnit_op_iff _).mpr hnu⟩⟩
  map_add _ _ := MinimalUnitizationHom.ext rfl rfl
  map_smul _ _ := MinimalUnitizationHom.ext rfl rfl
  map_comp {x y z} f g := MinimalUnitizationHom.ext (mul_comm _ _) (by
    let x₀ : A.Obj := x; let y₀ : A.Obj := y; let z₀ : A.Obj := z
    let f' : A.minimalUnitization.Hom z₀ y₀ :=
      ⟨f.fst, f.snd, fun h ↦ f.fst_eq_zero fun ⟨hyz, hnu⟩ ↦
        h ⟨congrArg (fun u : A.op.Obj ↦ (u : A.Obj)) hyz.symm,
          mt (A.hasEndUnit_op_iff z₀).mpr (by cases hyz; exact hnu)⟩⟩
    let g' : A.minimalUnitization.Hom y₀ x₀ :=
      ⟨g.fst, g.snd, fun h ↦ g.fst_eq_zero fun ⟨hxy, hnu⟩ ↦
        h ⟨congrArg (fun u : A.op.Obj ↦ (u : A.Obj)) hxy.symm,
          mt (A.hasEndUnit_op_iff y₀).mpr (by cases hxy; exact hnu)⟩⟩
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy hyz
      exact (A.op.minimalUnitization_comp_snd_diag f g).trans
        ((add_right_comm (A.comp g'.snd f'.snd) (f'.fst • g'.snd) (g'.fst • f'.snd)).trans
          (A.minimalUnitization_comp_snd_diag (x := x₀) g' f').symm)
    · subst hxy
      exact (A.op.minimalUnitization_comp_snd_of_ne_right hyz f g).trans
        (A.minimalUnitization_comp_snd_of_ne_left (x := z₀) (y := x₀)
          (fun h ↦ hyz h.symm) g' f').symm
    · subst hyz
      exact (A.op.minimalUnitization_comp_snd_of_ne_left hxy f g).trans
        (A.minimalUnitization_comp_snd_of_ne_right (x := y₀) (y := x₀)
          (fun h ↦ hxy h.symm) g' f').symm
    · exact (A.op.minimalUnitization_comp_snd_of_ne hxy hyz f g).trans
        (A.minimalUnitization_comp_snd_of_ne (x := z₀) (y := y₀) (z := x₀)
          (fun h ↦ hyz h.symm) (fun h ↦ hxy h.symm) g' f').symm)
  map_starHom _ := MinimalUnitizationHom.ext rfl rfl

@[simp, grind =] lemma opMinimalUnitizationFunctor_obj (x : A.op.Obj) :
    A.opMinimalUnitizationFunctor.obj x = x := rfl
@[simp, grind =] lemma opMinimalUnitizationFunctor_map_fst {x y : A.op.Obj}
    (f : A.op.minimalUnitization.Hom x y) : (A.opMinimalUnitizationFunctor.map f).fst = f.fst := rfl
@[simp, grind =] lemma opMinimalUnitizationFunctor_map_snd {x y : A.op.Obj}
    (f : A.op.minimalUnitization.Hom x y) : (A.opMinimalUnitizationFunctor.map f).snd = f.snd := rfl
@[simp, grind =] lemma opMinimalUnitizationFunctor_comp_toMinimalUnitization :
    A.opMinimalUnitizationFunctor.comp A.op.toMinimalUnitization = A.toMinimalUnitization.op :=
  CStarFunctor.ext rfl (heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    MinimalUnitizationHom.ext rfl rfl)

/-- `A.opMinimalUnitizationFunctor` is unital. -/
theorem opMinimalUnitizationFunctor_isUnital : A.opMinimalUnitizationFunctor.IsUnitalFunctor :=
  fun x ↦ by
    let x' : A.Obj := x
    by_cases hx : A.HasEndUnit x'
    · obtain ⟨e, hl, hr⟩ := hx
      rw [A.op.minimalUnitization_idObj_of_hasEndUnit hr hl]
      change A.opMinimalUnitizationFunctor.map _ = A.minimalUnitization.idObj x'
      rw [A.minimalUnitization_idObj_of_hasEndUnit hl hr]; exact MinimalUnitizationHom.ext rfl rfl
    · rw [A.op.minimalUnitization_idObj_of_not_hasEndUnit (mt (A.hasEndUnit_op_iff x').mp hx)]
      change A.opMinimalUnitizationFunctor.map _ = A.minimalUnitization.idObj x'
      rw [A.minimalUnitization_idObj_of_not_hasEndUnit hx]; exact MinimalUnitizationHom.ext rfl rfl

/-- Canonical unital $C^*$-isomorphism `A.minimalUnitization.op → A.op.minimalUnitization` inverse
to `A.opMinimalUnitizationFunctor`. -/
@[instance_reducible]
noncomputable def minimalUnitizationOpFunctor :
    CStarFunctor A.minimalUnitization.op A.op.minimalUnitization where
  obj x := x
  map g :=
    ⟨g.fst, g.snd, fun h ↦ g.fst_eq_zero fun ⟨hyx, hnu⟩ ↦ by
      cases hyx; exact h ⟨rfl, mt (A.hasEndUnit_op_iff _).mp hnu⟩⟩
  map_add _ _ := MinimalUnitizationHom.ext rfl rfl
  map_smul _ _ := MinimalUnitizationHom.ext rfl rfl
  map_comp {x y z} f g := MinimalUnitizationHom.ext (mul_comm _ _) (by
    let f' : A.op.minimalUnitization.Hom y z :=
      ⟨f.fst, f.snd, fun h ↦ f.fst_eq_zero fun ⟨hyz, hnu⟩ ↦ by
        cases hyz; exact h ⟨rfl, mt (A.hasEndUnit_op_iff _).mp hnu⟩⟩
    let g' : A.op.minimalUnitization.Hom x y :=
      ⟨g.fst, g.snd, fun h ↦ g.fst_eq_zero fun ⟨hxy, hnu⟩ ↦ by
        cases hxy; exact h ⟨rfl, mt (A.hasEndUnit_op_iff _).mp hnu⟩⟩
    exact (congrArg (fun u : A.minimalUnitization.op.Hom x z ↦ u.snd)
      (A.opMinimalUnitizationFunctor.map_comp f' g')).symm)
  map_starHom _ := MinimalUnitizationHom.ext rfl rfl

@[simp, grind =] lemma minimalUnitizationOpFunctor_obj (x : A.minimalUnitization.op.Obj) :
    A.minimalUnitizationOpFunctor.obj x = x := rfl
@[simp, grind =] lemma minimalUnitizationOpFunctor_map_fst {x y : A.minimalUnitization.op.Obj}
    (g : A.minimalUnitization.op.Hom x y) : (A.minimalUnitizationOpFunctor.map g).fst = g.fst := rfl
@[simp, grind =] lemma minimalUnitizationOpFunctor_map_snd {x y : A.minimalUnitization.op.Obj}
    (g : A.minimalUnitization.op.Hom x y) : (A.minimalUnitizationOpFunctor.map g).snd = g.snd := rfl
@[simp, grind =] lemma minimalUnitizationOpFunctor_comp_toMinimalUnitization_op :
    A.minimalUnitizationOpFunctor.comp A.toMinimalUnitization.op = A.op.toMinimalUnitization :=
  CStarFunctor.ext rfl (heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    MinimalUnitizationHom.ext rfl rfl)

/-- `A.minimalUnitizationOpFunctor` is unital. -/
theorem minimalUnitizationOpFunctor_isUnital : A.minimalUnitizationOpFunctor.IsUnitalFunctor :=
  fun x ↦ by
    let x' : A.Obj := x
    by_cases hx : A.HasEndUnit x'
    · obtain ⟨e, hl, hr⟩ := hx
      change A.minimalUnitizationOpFunctor.map (A.minimalUnitization.idObj x') =
        A.op.minimalUnitization.idObj x
      rw [A.minimalUnitization_idObj_of_hasEndUnit hl hr,
        A.op.minimalUnitization_idObj_of_hasEndUnit hr hl]
      exact MinimalUnitizationHom.ext rfl rfl
    · change A.minimalUnitizationOpFunctor.map (A.minimalUnitization.idObj x') =
        A.op.minimalUnitization.idObj x
      rw [A.minimalUnitization_idObj_of_not_hasEndUnit hx,
        A.op.minimalUnitization_idObj_of_not_hasEndUnit (mt (A.hasEndUnit_op_iff x').mp hx)]
      exact MinimalUnitizationHom.ext rfl rfl

@[simp, grind =] lemma minimalUnitizationOpFunctor_comp_opMinimalUnitizationFunctor :
    A.minimalUnitizationOpFunctor.comp A.opMinimalUnitizationFunctor =
      CStarFunctor.id A.op.minimalUnitization :=
  CStarFunctor.ext rfl (heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    MinimalUnitizationHom.ext rfl rfl)

@[simp, grind =] lemma opMinimalUnitizationFunctor_comp_minimalUnitizationOpFunctor :
    A.opMinimalUnitizationFunctor.comp A.minimalUnitizationOpFunctor =
      CStarFunctor.id A.minimalUnitization.op :=
  CStarFunctor.ext rfl (heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    MinimalUnitizationHom.ext rfl rfl)

/-- Canonical unitary equivalence `A.op.minimalUnitization ≃ᵤ A.minimalUnitization.op`. -/
noncomputable def opMinimalUnitizationUnitaryEquiv :
    A.op.minimalUnitization.UnitaryEquivalence A.minimalUnitization.op where
  functor := A.opMinimalUnitizationFunctor
  inverse := A.minimalUnitizationOpFunctor
  isUnital_functor := A.opMinimalUnitizationFunctor_isUnital
  isUnital_inverse := A.minimalUnitizationOpFunctor_isUnital
  unitIso x := UnitaryIso.refl A.op.minimalUnitization x
  unitIso_naturality {x y} f := by
    have hf : A.minimalUnitizationOpFunctor.map (A.opMinimalUnitizationFunctor.map f) = f :=
      MinimalUnitizationHom.ext rfl rfl
    change A.op.minimalUnitization.comp (A.op.minimalUnitization.idObj y) f =
      A.op.minimalUnitization.comp _ (A.op.minimalUnitization.idObj x)
    rw [hf, A.op.minimalUnitization.idObj_comp, A.op.minimalUnitization.comp_idObj]
  counitIso y := UnitaryIso.refl A.minimalUnitization.op y
  counitIso_naturality {x y} g := by
    have hg : A.opMinimalUnitizationFunctor.map (A.minimalUnitizationOpFunctor.map g) = g :=
      MinimalUnitizationHom.ext rfl rfl
    change A.minimalUnitization.op.comp (A.minimalUnitization.op.idObj y) _ =
      A.minimalUnitization.op.comp g (A.minimalUnitization.op.idObj x)
    rw [hg, A.minimalUnitization.op.idObj_comp, A.minimalUnitization.op.comp_idObj]

@[simp, grind =] lemma opMinimalUnitizationUnitaryEquiv_functor :
    A.opMinimalUnitizationUnitaryEquiv.functor = A.opMinimalUnitizationFunctor := rfl
@[simp, grind =] lemma opMinimalUnitizationUnitaryEquiv_inverse :
    A.opMinimalUnitizationUnitaryEquiv.inverse = A.minimalUnitizationOpFunctor := rfl

end UnitalEquiv

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

open scoped ZeroAtInfty

/-- Positive non-vacuity witness: the single-object $C^*$-category `ofCStarAlgebra ℂ` has
nontrivial morphism spaces and admits a two-sided endomorphism unit. -/
theorem hasEndUnit_ofCStarAlgebra_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (ofCStarAlgebra.{0, 0} ℂ).HasEndUnit PUnit.unit :=
  ⟨inferInstanceAs (Nontrivial ℂ),
    (ofCStarAlgebra.{0, 0} ℂ).hasEndUnit_of_hasIdentities PUnit.unit⟩

/-- Negative non-vacuity witness: the single-object $C^*$-category `ofCStarAlgebra C₀(ℕ, ℂ)` has
nontrivial morphism spaces and admits no two-sided endomorphism unit, while its canonical ideal
`minimalUnitizationIdeal` inside `minimalUnitization` is nontrivial, proper, and essential. -/
theorem not_hasEndUnit_ofCStarAlgebra_zeroAtInfty :
    let A₀ := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    Nontrivial (A₀.Hom PUnit.unit PUnit.unit) ∧
      ¬ A₀.HasEndUnit PUnit.unit ∧
      A₀.minimalUnitizationIdeal ≠ ⊥ ∧
      A₀.minimalUnitizationIdeal ≠ ⊤ ∧
      A₀.minimalUnitizationIdeal.IsEssential := by
  let A₀ := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
  let u : A₀.minimalUnitization.Obj := PUnit.unit
  obtain ⟨h_nt, h_nonunital⟩ := not_isUnital_ofCStarAlgebra_zeroAtInfty_nat
  have h_no_unit : ¬ A₀.HasEndUnit PUnit.unit := fun ⟨e, hl, hr⟩ ↦
    h_nonunital ⟨{ idObj := fun _ ↦ e, idObj_comp := fun f ↦ hl f, comp_idObj := fun f ↦ hr f }⟩
  refine ⟨h_nt, h_no_unit, ?_, fun htop ↦ ?_, A₀.minimalUnitizationIdeal_isEssential⟩
  · intro hbot
    have _ : Nontrivial C₀(ℕ, ℂ) := h_nt
    obtain ⟨f, hf⟩ := exists_ne (0 : C₀(ℕ, ℂ))
    let fH : A₀.minimalUnitization.Hom u u := ⟨0, f, fun _ ↦ rfl⟩
    have hmem : fH ∈ A₀.minimalUnitizationIdeal.hom u u := rfl
    rw [hbot, CStarIdeal.bot_hom, Submodule.mem_bot] at hmem
    exact hf (congrArg MinimalUnitizationHom.snd hmem)
  · have hmem : A₀.minimalUnitization.idObj u ∈ A₀.minimalUnitizationIdeal.hom u u := by
      rw [htop]; trivial
    rw [mem_minimalUnitizationIdeal_hom, A₀.minimalUnitization_idObj_of_not_hasEndUnit h_no_unit]
      at hmem
    exact one_ne_zero hmem

/-- Hypothesis-sharpness witness: on the nontrivial already-unital $C^*$-category
`A₁ = ofCStarAlgebra ℂ`, the faithful nonzero $C^*$-functor `z ↦ (z, 0)` into
`B₁ = ofCStarAlgebra (ℂ × ℂ)` does not preserve the local endomorphism unit, and consequently its
extension `liftMinimalUnitization` is not unital (nor does any unital extension exist). -/
theorem not_liftMinimalUnitization_isUnital_of_hasEndUnit :
    let A₁ := ofCStarAlgebra.{0, 0} ℂ
    let B₁ := ofCStarAlgebra.{0, 0} (ℂ × ℂ)
    ∃ F : CStarFunctor A₁ B₁,
      Nontrivial (A₁.Hom PUnit.unit PUnit.unit) ∧
      Nontrivial (B₁.Hom PUnit.unit PUnit.unit) ∧
      A₁.HasEndUnit PUnit.unit ∧
      F.IsFaithful ∧
      ¬ F.liftMinimalUnitization.IsUnitalFunctor ∧
      ¬ ∃ G : CStarFunctor A₁.minimalUnitization B₁,
          G.IsUnitalFunctor ∧ G.comp A₁.toMinimalUnitization = F := by
  let A₁ := ofCStarAlgebra.{0, 0} ℂ
  let B₁ := ofCStarAlgebra.{0, 0} (ℂ × ℂ)
  let F : CStarFunctor A₁ B₁ :=
    { obj := fun _ ↦ PUnit.unit
      map := fun z ↦ ((z : ℂ), (0 : ℂ))
      map_add := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul := fun c _ ↦ Prod.ext rfl (mul_zero c).symm
      map_comp := fun _ _ ↦ Prod.ext rfl (mul_zero 0).symm
      map_starHom := fun _ ↦ Prod.ext rfl (star_zero ℂ).symm }
  have h_faithful : F.IsFaithful := fun _ _ _ _ h ↦ congrArg Prod.fst h
  have h_not_unital : ¬ F.liftMinimalUnitization.IsUnitalFunctor := fun hun ↦ by
    have h1 : F.map (x := PUnit.unit) (y := PUnit.unit) (1 : ℂ) = B₁.idObj (F.obj PUnit.unit) :=
      F.liftMinimalUnitization_isUnital_iff.mp hun (1 : ℂ)
        (fun f : ℂ ↦ one_mul f) (fun f : ℂ ↦ mul_one f)
    exact zero_ne_one (congrArg Prod.snd h1)
  refine ⟨F, inferInstanceAs (Nontrivial ℂ), inferInstanceAs (Nontrivial (ℂ × ℂ)),
    A₁.hasEndUnit_of_hasIdentities PUnit.unit, h_faithful, h_not_unital, ?_⟩
  rintro ⟨G, hGu, hGe⟩
  exact h_not_unital (F.liftMinimalUnitization_unique hGu hGe ▸ hGu)

end Witnesses

end CStarCategory
