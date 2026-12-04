module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants

/-!
# Oeljeklaus–Toma Manifolds, Admissible Unit Subgroups, and Quotient Complex Structure

Construction of Oeljeklaus–Toma compact complex manifolds associated to number fields with at least
one real infinite place and an admissible subgroup of totally positive algebraic integer units,
including the logarithmic trivialization of the upper-half-plane domain, Dirichlet-unit existence of
admissible subgroups when a complex place is present, the semidirect action of translations and
totally positive units, proper discontinuity, Hausdorffness, compactness, connectedness, and complex
manifold structure under standard Lean axioms.

## Main declarations

- `OeljeklausToma.RealPlace`, `OeljeklausToma.ComplexPlace`, `OeljeklausToma.realEmb`,
  `OeljeklausToma.ComplexEmbeddingChoice`, `OeljeklausToma.defaultComplexEmbeddingChoice`.
- `OeljeklausToma.otModelSpace`, `OeljeklausToma.otLogSpace`,
  `OeljeklausToma.finrank_complex_otModelSpace`, `OeljeklausToma.otDomain`,
  `OeljeklausToma.otLogDiffeomorph`.
- `OeljeklausToma.realLogMap`, `OeljeklausToma.realLogSubmodule`,
  `OeljeklausToma.IsAdmissibleSubgroup`, `OeljeklausToma.IsAdmissibleSubgroup.realLogEquiv`,
  `OeljeklausToma.IsAdmissibleSubgroup.finrank_additive`,
  `OeljeklausToma.exists_isAdmissibleSubgroup`.
- `OeljeklausToma.OTGroup`, `OeljeklausToma.OTGroup.mulEquivSemidirectProduct`,
  `OeljeklausToma.translationEquivMixedSpace`, `OeljeklausToma.translationBasis`,
  `OeljeklausToma.translationSubmodule`, `OeljeklausToma.otManifold`,
  `OeljeklausToma.exists_otManifold_cubic23`.
-/

@[expose] public section
noncomputable section

open NumberField NumberField.InfinitePlace Set TopologicalSpace
open scoped Manifold ContDiff

namespace OeljeklausToma

/-! ### Archimedean places and complex embedding choices -/

/-- A real infinite place of a field `K`. -/
@[ext]
structure RealPlace (K : Type*) [Field K] where
  /-- The underlying infinite place. -/
  place : InfinitePlace K
  /-- Proof that `place` is real. -/
  isReal : place.IsReal

/-- A complex infinite place of a field `K`. -/
@[ext]
structure ComplexPlace (K : Type*) [Field K] where
  /-- The underlying infinite place. -/
  place : InfinitePlace K
  /-- Proof that `place` is complex. -/
  isComplex : place.IsComplex

/-- Equivalence between `RealPlace K` and `{w : InfinitePlace K // w.IsReal}`. -/
def RealPlace.equivSubtype (K : Type*) [Field K] :
    RealPlace K ≃ {w : InfinitePlace K // w.IsReal} where
  toFun w := ⟨w.place, w.isReal⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `ComplexPlace K` and `{w : InfinitePlace K // w.IsComplex}`. -/
def ComplexPlace.equivSubtype (K : Type*) [Field K] :
    ComplexPlace K ≃ {w : InfinitePlace K // w.IsComplex} where
  toFun v := ⟨v.place, v.isComplex⟩
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeRealPlace (K : Type*) [Field K] [NumberField K] : Fintype (RealPlace K) := by
  classical
  exact Fintype.ofEquiv {w : InfinitePlace K // w.IsReal} (RealPlace.equivSubtype K).symm

instance instFintypeComplexPlace (K : Type*) [Field K] [NumberField K] :
    Fintype (ComplexPlace K) := by
  classical
  exact Fintype.ofEquiv {w : InfinitePlace K // w.IsComplex} (ComplexPlace.equivSubtype K).symm

/-- The cardinality of `RealPlace K` is `nrRealPlaces K`. -/
@[simp, grind =]
theorem card_realPlace (K : Type*) [Field K] [NumberField K] :
    Fintype.card (RealPlace K) = nrRealPlaces K := by
  classical
  exact Fintype.card_congr (RealPlace.equivSubtype K)

/-- The cardinality of `ComplexPlace K` is `nrComplexPlaces K`. -/
@[simp, grind =]
theorem card_complexPlace (K : Type*) [Field K] [NumberField K] :
    Fintype.card (ComplexPlace K) = nrComplexPlaces K := by
  classical
  exact Fintype.card_congr (ComplexPlace.equivSubtype K)

/-- `RealPlace K` is nonempty if and only if `0 < nrRealPlaces K`. -/
theorem nonempty_realPlace_iff (K : Type*) [Field K] [NumberField K] :
    Nonempty (RealPlace K) ↔ 0 < nrRealPlaces K := by
  rw [← card_realPlace K, Fintype.card_pos_iff]

/-- `ComplexPlace K` is nonempty if and only if `0 < nrComplexPlaces K`. -/
theorem nonempty_complexPlace_iff (K : Type*) [Field K] [NumberField K] :
    Nonempty (ComplexPlace K) ↔ 0 < nrComplexPlaces K := by
  rw [← card_complexPlace K, Fintype.card_pos_iff]

/-- The canonical real ring embedding `K →+* ℝ` attached to a real place `w : RealPlace K`. -/
def realEmb {K : Type*} [Field K] (w : RealPlace K) : K →+* ℝ :=
  embedding_of_isReal w.isReal

/-- Definitional formula for `OeljeklausToma.realEmb`. -/
theorem realEmb_def {K : Type*} [Field K] (w : RealPlace K) :
    realEmb w = embedding_of_isReal w.isReal := by
  rw [realEmb]

/-- Coercing `realEmb w x` to `ℂ` recovers `w.place.embedding x`. -/
@[simp, grind =]
theorem coe_realEmb_apply {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    ((realEmb w x : ℝ) : ℂ) = w.place.embedding x := by
  rw [realEmb_def, embedding_of_isReal_apply]

/-- The absolute value of `realEmb w x` equals the infinite place valuation `w.place x`. -/
@[simp, grind =]
theorem abs_realEmb_apply {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    |realEmb w x| = w.place x := by
  rw [realEmb_def, ← Real.norm_eq_abs, norm_embedding_of_isReal]

/-- For a totally positive element `x : K`, `realEmb w x` is strictly positive at every real
place `w`. -/
theorem realEmb_pos_of_isTotallyPositive {K : Type*} [Field K] {x : K}
    (hx : IsTotallyPositive x) (w : RealPlace K) : 0 < realEmb w x := by
  rw [realEmb_def]
  exact isTotallyPositive_iff.mp hx w.place w.isReal

/-- For a totally positive element `x : K`, `realEmb w x` equals the place valuation `w.place x`. -/
theorem realEmb_eq_place_of_isTotallyPositive {K : Type*} [Field K] {x : K}
    (hx : IsTotallyPositive x) (w : RealPlace K) : realEmb w x = w.place x := by
  rw [← abs_realEmb_apply, abs_of_pos (realEmb_pos_of_isTotallyPositive hx w)]

/-- A choice of representative complex ring embedding `K →+* ℂ` for each complex infinite place of
`K`, corresponding to Oeljeklaus and Toma's choice of `t` pairwise non-conjugate complex embeddings
`σ_{s+1}, …, σ_{s+t}`. -/
@[ext]
structure ComplexEmbeddingChoice (K : Type*) [Field K] where
  /-- Representative complex embedding `K →+* ℂ` for each `v : ComplexPlace K`. -/
  emb : ComplexPlace K → (K →+* ℂ)
  /-- Each chosen embedding induces its indexing complex infinite place. -/
  mk_emb : ∀ v : ComplexPlace K, InfinitePlace.mk (emb v) = v.place

/-- Canonical choice of complex embeddings selecting `v.place.embedding` at every complex place. -/
def defaultComplexEmbeddingChoice (K : Type*) [Field K] : ComplexEmbeddingChoice K where
  emb v := v.place.embedding
  mk_emb v := v.place.mk_embedding

/-- Definitional formula for `defaultComplexEmbeddingChoice`. -/
@[simp, grind =]
theorem defaultComplexEmbeddingChoice_emb {K : Type*} [Field K] (v : ComplexPlace K) :
    (defaultComplexEmbeddingChoice K).emb v = v.place.embedding := by
  rw [defaultComplexEmbeddingChoice]

instance instInhabitedComplexEmbeddingChoice (K : Type*) [Field K] :
    Inhabited (ComplexEmbeddingChoice K) :=
  ⟨defaultComplexEmbeddingChoice K⟩

/-- The complex norm of `σ.emb v x` agrees with the place valuation `v.place x`. -/
@[simp, grind =]
theorem ComplexEmbeddingChoice.norm_emb_apply {K : Type*} [Field K]
    (σ : ComplexEmbeddingChoice K) (v : ComplexPlace K) (x : K) :
    ‖σ.emb v x‖ = v.place x := by
  rw [← σ.mk_emb v, InfinitePlace.apply]

/-- Each chosen complex embedding `σ.emb v` is non-real (`¬ ComplexEmbedding.IsReal (σ.emb v)`). -/
theorem ComplexEmbeddingChoice.not_isReal_emb {K : Type*} [Field K]
    (σ : ComplexEmbeddingChoice K) (v : ComplexPlace K) :
    ¬ ComplexEmbedding.IsReal (σ.emb v) := by
  rw [← isReal_mk_iff, σ.mk_emb v, not_isReal_iff_isComplex]
  exact v.isComplex

/-- For every complex place `v`, `σ.emb v` is either `v.place.embedding` or its conjugate. -/
theorem ComplexEmbeddingChoice.emb_eq_or_eq_conjugate {K : Type*} [Field K]
    (σ : ComplexEmbeddingChoice K) (v : ComplexPlace K) :
    σ.emb v = v.place.embedding ∨ σ.emb v = ComplexEmbedding.conjugate v.place.embedding := by
  have h := mk_eq_iff.mp (v.place.mk_embedding.trans (σ.mk_emb v).symm)
  rcases h with h1 | h2
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

/-! ### Ambient model space, upper-half-plane product domain, and logarithmic diffeomorphism -/

/-- Ambient complex vector space `(RealPlace K → ℂ) × (ComplexPlace K → ℂ) ≅ ℂ^{s+t}` on which
Oeljeklaus–Toma domains and manifolds are modelled. -/
abbrev otModelSpace (K : Type*) [Field K] :=
  (RealPlace K → ℂ) × (ComplexPlace K → ℂ)

/-- Real logarithmic coordinate space `(RealPlace K → ℝ) × (RealPlace K → ℝ) × (ComplexPlace K → ℂ)`
separating `log (Im z_w)` from the real translation coordinates `(Re z_w, w_v)`. -/
abbrev otLogSpace (K : Type*) [Field K] :=
  (RealPlace K → ℝ) × (RealPlace K → ℝ) × (ComplexPlace K → ℂ)

/-- The complex dimension of `otModelSpace K` is `nrRealPlaces K + nrComplexPlaces K`. -/
theorem finrank_complex_otModelSpace (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℂ (otModelSpace K) = nrRealPlaces K + nrComplexPlaces K := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, card_realPlace, card_complexPlace]

/-- The real dimension of `otModelSpace K` is `2 * (nrRealPlaces K + nrComplexPlaces K)`. -/
theorem finrank_real_otModelSpace (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (otModelSpace K) = 2 * (nrRealPlaces K + nrComplexPlaces K) := by
  rw [finrank_real_of_complex, finrank_complex_otModelSpace]

/-- The Oeljeklaus–Toma domain `ℍ^s × ℂ^t` inside `otModelSpace K`, defined as the open subset of
pairs `(z, w)` with `0 < (z i).im` at every real place `i : RealPlace K`. -/
def otDomain (K : Type*) [Field K] [NumberField K] : Opens (otModelSpace K) where
  carrier := {p : otModelSpace K | ∀ w : RealPlace K, 0 < (p.1 w).im}
  is_open' := by
    have heq : {p : otModelSpace K | ∀ w : RealPlace K, 0 < (p.1 w).im} =
        ⋂ w : RealPlace K, {p : otModelSpace K | 0 < (p.1 w).im} := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp ((continuous_apply w).comp
        continuous_fst))

/-- Membership characterization for `OeljeklausToma.otDomain`. -/
@[simp, grind =]
theorem mem_otDomain {K : Type*} [Field K] [NumberField K] {p : otModelSpace K} :
    p ∈ otDomain K ↔ ∀ w : RealPlace K, 0 < (p.1 w).im := by
  change (∀ w : RealPlace K, 0 < (p.1 w).im) ↔ _
  rfl

/-- At every point `p : otDomain K` and real place `w`, the imaginary part `(p.1.1 w).im` is
strictly positive. -/
theorem im_pos_of_otDomain {K : Type*} [Field K] [NumberField K]
    (p : otDomain K) (w : RealPlace K) : 0 < (p.1.1 w).im :=
  mem_otDomain.mp p.2 w

/-- Canonical basepoint `((fun _ ↦ Complex.I), 0)` in `otDomain K`. -/
def otDomainBasepoint (K : Type*) [Field K] [NumberField K] : otDomain K :=
  ⟨(fun _ ↦ Complex.I, 0), mem_otDomain.mpr fun _ ↦ by simp⟩

/-- Coercion of `otDomainBasepoint K` to `otModelSpace K`. -/
@[simp, grind =]
theorem coe_otDomainBasepoint (K : Type*) [Field K] [NumberField K] :
    (otDomainBasepoint K : otModelSpace K) = (fun _ ↦ Complex.I, 0) := by
  rw [otDomainBasepoint]

instance instInhabitedOtDomain (K : Type*) [Field K] [NumberField K] :
    Inhabited (otDomain K) :=
  ⟨otDomainBasepoint K⟩

/-- `otDomain K` is a convex subset of `otModelSpace K`. -/
theorem convex_otDomain (K : Type*) [Field K] [NumberField K] :
    Convex ℝ (otDomain K : Set (otModelSpace K)) := by
  intro p hp q hq a b ha hb hab
  rw [SetLike.mem_coe, mem_otDomain] at hp hq ⊢
  intro w
  have him_eq : ((a • p + b • q).1 w).im = a * (p.1 w).im + b * (q.1 w).im := by
    simp [Complex.real_smul]
  rw [him_eq]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add, zero_mul] at hab ⊢
    subst hab
    simpa using hq w
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp w)) (mul_nonneg hb (hq w).le)

instance instConnectedSpaceOtDomain (K : Type*) [Field K] [NumberField K] :
    ConnectedSpace (otDomain K) :=
  Subtype.connectedSpace ⟨⟨(otDomainBasepoint K).1, (otDomainBasepoint K).2⟩,
    (convex_otDomain K).isPreconnected⟩

instance instLocallyCompactSpaceOtDomain (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (otDomain K) :=
  (otDomain K).isOpen.locallyCompactSpace

/-- Smooth real diffeomorphism
`otLogSpace K ≃ₘ⟮𝓘(ℝ, otLogSpace K), 𝓘(ℝ, otModelSpace K)⟯ otDomain K` sending `(η, x, w)` to
`((x_i + i exp(η_i))_i, w)` with inverse `p ↦ (log(Im z_i), Re z_i, w)`. -/
def otLogDiffeomorph (K : Type*) [Field K] [NumberField K] :
    otLogSpace K ≃ₘ⟮𝓘(ℝ, otLogSpace K), 𝓘(ℝ, otModelSpace K)⟯ otDomain K where
  toEquiv :=
    { toFun := fun q ↦ ⟨(fun w ↦ ⟨q.2.1 w, Real.exp (q.1 w)⟩, q.2.2),
        mem_otDomain.mpr fun w ↦ Real.exp_pos (q.1 w)⟩
      invFun := fun p ↦ (fun w ↦ Real.log (p.1.1 w).im, fun w ↦ (p.1.1 w).re, p.1.2)
      left_inv := fun q ↦ by
        rcases q with ⟨η, x, w⟩
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · funext i; exact Real.log_exp (η i)
        · rfl
      right_inv := fun p ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        funext i
        exact Complex.ext rfl (Real.exp_log (im_pos_of_otDomain p i)) }
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (otDomain K), contMDiff_iff_contDiff]
    change ContDiff ℝ ∞ (fun q : otLogSpace K ↦
      ((fun w ↦ ⟨q.2.1 w, Real.exp (q.1 w)⟩, q.2.2) : otModelSpace K))
    have heq : (fun q : otLogSpace K ↦
        ((fun w ↦ ⟨q.2.1 w, Real.exp (q.1 w)⟩, q.2.2) : otModelSpace K)) =
        fun q : otLogSpace K ↦
          (fun w ↦ Complex.ofRealCLM (q.2.1 w) +
            Complex.ofRealCLM (Real.exp (q.1 w)) * Complex.I, q.2.2) := by
      ext q i
      · apply Complex.ext <;> simp [-Complex.ofReal_exp]
      · rfl
    rw [heq]
    fun_prop
  contMDiff_invFun := by
    intro p
    let G : otModelSpace K → otLogSpace K :=
      fun q ↦ (fun w ↦ Real.log (Complex.imCLM (q.1 w)),
        fun w ↦ Complex.reCLM (q.1 w), q.2)
    rw [← TauCeti.contMDiffAt_extend_subtypeVal_iff (U := otDomain K) G]
    have hG_diff : ContDiffAt ℝ ∞ G p.1 := by
      refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun w ↦ ?_) (by fun_prop)
      have him : ContDiff ℝ ∞ (fun q : otModelSpace K ↦ Complex.imCLM (q.1 w)) := by fun_prop
      exact ContDiffAt.comp p.1
        (Real.contDiffAt_log.mpr (by simpa using (im_pos_of_otDomain p w).ne')) him.contDiffAt
    refine hG_diff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(otDomain K).isOpen.mem_nhds p.2] with q hq
    exact Subtype.val_injective.extend_apply
      (fun p : otDomain K ↦ (fun w ↦ Real.log (p.1.1 w).im, fun w ↦ (p.1.1 w).re, p.1.2))
      G ⟨q, hq⟩

/-- Definitional formula for `otLogDiffeomorph K`. -/
@[simp, grind =]
theorem coe_otLogDiffeomorph_apply {K : Type*} [Field K] [NumberField K] (q : otLogSpace K) :
    (otLogDiffeomorph K q : otModelSpace K) =
      (fun w ↦ ⟨q.2.1 w, Real.exp (q.1 w)⟩, q.2.2) :=
  rfl

/-- Definitional formula for `(otLogDiffeomorph K).symm`. -/
@[simp, grind =]
theorem otLogDiffeomorph_symm_apply {K : Type*} [Field K] [NumberField K] (p : otDomain K) :
    (otLogDiffeomorph K).symm p =
      (fun w ↦ Real.log (p.1.1 w).im, fun w ↦ (p.1.1 w).re, p.1.2) :=
  rfl

/-! ### Admissible subgroups of totally positive units and Oeljeklaus–Toma existence -/

/-- Logarithmic projection `Additive (𝓞 K)ˣ →+ (RealPlace K → ℝ)` recording `log (w.place u)` at
each real infinite place `w : RealPlace K`. -/
def realLogMap (K : Type*) [Field K] : Additive (𝓞 K)ˣ →+ (RealPlace K → ℝ) where
  toFun u w := Real.log (w.place (((Additive.toMul u : (𝓞 K)ˣ) : 𝓞 K) : K))
  map_zero' := by
    ext w
    change Real.log (w.place (((1 : (𝓞 K)ˣ) : 𝓞 K) : K)) = 0
    simp
  map_add' u₁ u₂ := by
    ext w
    simp only [Pi.add_apply]
    have hmul : (((Additive.toMul u₁ : (𝓞 K)ˣ) *
        (Additive.toMul u₂ : (𝓞 K)ˣ) : (𝓞 K)ˣ) : K) =
        (((Additive.toMul u₁ : (𝓞 K)ˣ) : 𝓞 K) : K) *
          (((Additive.toMul u₂ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [Units.val_mul]
      exact (algebraMap (𝓞 K) K).map_mul _ _
    change Real.log (w.place (((Additive.toMul u₁ : (𝓞 K)ˣ) *
        (Additive.toMul u₂ : (𝓞 K)ˣ) : (𝓞 K)ˣ) : K)) = _
    rw [hmul, map_mul, Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne']

/-- Pointwise evaluation of `realLogMap K`. -/
@[simp, grind =]
theorem realLogMap_apply {K : Type*} [Field K] (u : (𝓞 K)ˣ) (w : RealPlace K) :
    realLogMap K (Additive.ofMul u) w = Real.log (w.place (u : K)) := by
  rw [realLogMap]; rfl

/-- For a totally positive unit `u ∈ totallyPositiveIntegerUnits`, `realLogMap K` evaluates to
`Real.log (realEmb w u)`. -/
theorem realLogMap_apply_of_totallyPositive {K : Type*} [Field K] {u : (𝓞 K)ˣ}
    (hu : u ∈ totallyPositiveIntegerUnits) (w : RealPlace K) :
    realLogMap K (Additive.ofMul u) w = Real.log (realEmb w (u : K)) := by
  rw [realLogMap_apply,
    realEmb_eq_place_of_isTotallyPositive (mem_totallyPositiveIntegerUnits.mp hu) w]

/-- Image of a unit subgroup `U : Subgroup (𝓞 K)ˣ` under `realLogMap K`, viewed as a `ℤ`-submodule
of `RealPlace K → ℝ`. -/
def realLogSubmodule {K : Type*} [Field K] (U : Subgroup (𝓞 K)ˣ) :
    Submodule ℤ (RealPlace K → ℝ) :=
  (U.toAddSubgroup.map (realLogMap K)).toIntSubmodule

/-- Membership in `realLogSubmodule U`. -/
@[simp, grind =]
theorem mem_realLogSubmodule {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    {x : RealPlace K → ℝ} :
    x ∈ realLogSubmodule U ↔ ∃ u ∈ U, realLogMap K (Additive.ofMul u) = x := by
  rw [realLogSubmodule]
  change x ∈ U.toAddSubgroup.map (realLogMap K) ↔ _
  rw [AddSubgroup.mem_map]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨Additive.toMul a, ha, hax⟩,
    fun ⟨u, hu, hux⟩ ↦ ⟨Additive.ofMul u, hu, hux⟩⟩

/-- **Admissible unit subgroup** in the sense of Oeljeklaus and Toma (2005, Section 1): `K` has at
least one real place (`0 < nrRealPlaces K`), `U` consists of totally positive integer units, and
its real logarithmic image `realLogSubmodule U` is a full-rank discrete `ℤ`-lattice in
`RealPlace K → ℝ`. -/
structure IsAdmissibleSubgroup {K : Type*} [Field K] [NumberField K]
    (U : Subgroup (𝓞 K)ˣ) : Prop where
  /-- `K` has at least one real infinite place (`s ≥ 1`). -/
  nrRealPlaces_pos : 0 < nrRealPlaces K
  /-- Every unit in `U` is totally positive at all real places of `K`. -/
  le_totallyPositive : U ≤ totallyPositiveIntegerUnits
  /-- The real logarithmic image `realLogSubmodule U` is discrete in `RealPlace K → ℝ`. -/
  discrete_realLogSubmodule : DiscreteTopology (realLogSubmodule U)
  /-- The real logarithmic image `realLogSubmodule U` spans `RealPlace K → ℝ` over `ℝ`. -/
  span_realLogSubmodule : Submodule.span ℝ (realLogSubmodule U : Set (RealPlace K → ℝ)) = ⊤

/-- Definitional characterization of `OeljeklausToma.IsAdmissibleSubgroup`. -/
theorem isAdmissibleSubgroup_def {K : Type*} [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ) :
    IsAdmissibleSubgroup U ↔
      0 < nrRealPlaces K ∧ U ≤ totallyPositiveIntegerUnits ∧
        DiscreteTopology (realLogSubmodule U) ∧
        Submodule.span ℝ (realLogSubmodule U : Set (RealPlace K → ℝ)) = ⊤ :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Simp characterization of `OeljeklausToma.IsAdmissibleSubgroup`. -/
@[simp, grind =]
theorem isAdmissibleSubgroup_iff {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ} :
    IsAdmissibleSubgroup U ↔
      0 < nrRealPlaces K ∧ U ≤ totallyPositiveIntegerUnits ∧
        DiscreteTopology (realLogSubmodule U) ∧
        Submodule.span ℝ (realLogSubmodule U : Set (RealPlace K → ℝ)) = ⊤ :=
  isAdmissibleSubgroup_def U

/-- If `U` is admissible, `RealPlace K` is nonempty. -/
theorem IsAdmissibleSubgroup.nonempty_realPlace {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) : Nonempty (RealPlace K) :=
  (nonempty_realPlace_iff K).mpr hadm.nrRealPlaces_pos

/-- If `U` is admissible, `realLogSubmodule U` is a full `ℤ`-lattice in `RealPlace K → ℝ`. -/
theorem IsAdmissibleSubgroup.isZLattice_realLogSubmodule {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    let _ := hadm.discrete_realLogSubmodule
    IsZLattice ℝ (realLogSubmodule U) := by
  let _ := hadm.discrete_realLogSubmodule
  exact ⟨hadm.span_realLogSubmodule⟩

/-- Restriction of `realLogMap K` to a subgroup `U` as a `ℤ`-linear map into
`realLogSubmodule U`. -/
def realLogRestrict {K : Type*} [Field K] (U : Subgroup (𝓞 K)ˣ) :
    Additive U →ₗ[ℤ] realLogSubmodule U :=
  { toFun := fun u ↦ ⟨realLogMap K (Additive.ofMul (u.toMul : (𝓞 K)ˣ)),
      mem_realLogSubmodule.mpr ⟨(u.toMul : (𝓞 K)ˣ), u.toMul.2, rfl⟩⟩
    map_add' := fun u₁ u₂ ↦ Subtype.ext (by
      change realLogMap K (Additive.ofMul ((u₁.toMul * u₂.toMul : U) : (𝓞 K)ˣ)) =
        realLogMap K (Additive.ofMul (u₁.toMul : (𝓞 K)ˣ)) +
          realLogMap K (Additive.ofMul (u₂.toMul : (𝓞 K)ˣ))
      rw [Subgroup.coe_mul, ofMul_mul, map_add])
    map_smul' := fun n u ↦ Subtype.ext (by
      change realLogMap K (Additive.ofMul (((u.toMul ^ n : U) : (𝓞 K)ˣ))) =
        n • realLogMap K (Additive.ofMul (u.toMul : (𝓞 K)ˣ))
      rw [Subgroup.coe_zpow, ofMul_zpow, map_zsmul]) }

/-- Underlying vector of `realLogRestrict U`. -/
@[simp, grind =]
theorem coe_realLogRestrict_apply {K : Type*} [Field K] (U : Subgroup (𝓞 K)ˣ) (u : U) :
    (realLogRestrict U (Additive.ofMul u) : RealPlace K → ℝ) =
      realLogMap K (Additive.ofMul (u : (𝓞 K)ˣ)) := by
  rw [realLogRestrict]; rfl

/-- When `0 < nrRealPlaces K`, `realLogMap K` has trivial kernel on `totallyPositiveIntegerUnits`,
so `realLogRestrict U` is injective on any subgroup `U ≤ totallyPositiveIntegerUnits`. -/
theorem injective_realLogRestrict {K : Type*} [Field K] [NumberField K]
    (hs : 0 < nrRealPlaces K) {U : Subgroup (𝓞 K)ˣ} (hU : U ≤ totallyPositiveIntegerUnits) :
    Function.Injective (realLogRestrict U) := by
  obtain ⟨w₀⟩ := (nonempty_realPlace_iff K).mpr hs
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hw₀ : realLogMap K (Additive.ofMul (u.toMul : (𝓞 K)ˣ)) w₀ = 0 := by
    have hval := congrArg Subtype.val hu
    rw [← ofMul_toMul u, coe_realLogRestrict_apply] at hval
    exact congrFun hval w₀
  rw [realLogMap_apply_of_totallyPositive (hU u.toMul.2) w₀] at hw₀
  have hpos : 0 < realEmb w₀ ((u.toMul : (𝓞 K)ˣ) : K) :=
    realEmb_pos_of_isTotallyPositive (mem_totallyPositiveIntegerUnits.mp (hU u.toMul.2)) w₀
  have hemb1 : realEmb w₀ ((u.toMul : (𝓞 K)ˣ) : K) = 1 := by
    have hexp := congrArg Real.exp hw₀
    rwa [Real.exp_log hpos, Real.exp_zero] at hexp
  have hK1 : ((u.toMul : (𝓞 K)ˣ) : K) = 1 :=
    (realEmb w₀).injective (hemb1.trans (map_one _).symm)
  have hO1 : ((u.toMul : (𝓞 K)ˣ) : 𝓞 K) = 1 := RingOfIntegers.ext hK1
  have hu1 : u.toMul = 1 := Subtype.ext (Units.ext hO1)
  exact Additive.toMul.injective hu1

/-- `ℤ`-linear equivalence `Additive U ≃ₗ[ℤ] realLogSubmodule U` for an admissible subgroup `U`. -/
def IsAdmissibleSubgroup.realLogEquiv {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    Additive U ≃ₗ[ℤ] realLogSubmodule U :=
  LinearEquiv.ofBijective (realLogRestrict U) ⟨injective_realLogRestrict hadm.nrRealPlaces_pos
    hadm.le_totallyPositive, fun ⟨y, hy⟩ ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_realLogSubmodule.mp hy
      exact ⟨Additive.ofMul ⟨u, hu⟩, Subtype.ext (coe_realLogRestrict_apply U ⟨u, hu⟩)⟩⟩

/-- For an admissible subgroup `U`, `Additive U` has `ℤ`-rank `nrRealPlaces K`. -/
theorem IsAdmissibleSubgroup.finrank_additive {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    Module.finrank ℤ (Additive U) = nrRealPlaces K := by
  let _ := hadm.discrete_realLogSubmodule
  have : IsZLattice ℝ (realLogSubmodule U) := hadm.isZLattice_realLogSubmodule
  rw [hadm.realLogEquiv.finrank_eq, ZLattice.rank ℝ (realLogSubmodule U),
    Module.finrank_pi, card_realPlace]

/-- **Oeljeklaus–Toma existence of admissible unit subgroups** (Oeljeklaus–Toma 2005, Lemma 1.1):
every number field `K` with `0 < nrRealPlaces K` and `0 < nrComplexPlaces K` admits an admissible
subgroup `U : Subgroup (𝓞 K)ˣ` of totally positive integer units. -/
theorem exists_isAdmissibleSubgroup {K : Type*} [Field K] [NumberField K]
    (hs : 0 < nrRealPlaces K) (ht : 0 < nrComplexPlaces K) :
    ∃ U : Subgroup (𝓞 K)ˣ, IsAdmissibleSubgroup U := by
  classical
  obtain ⟨v₀⟩ := (nonempty_complexPlace_iff K).mpr ht
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let proj : NumberField.Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] (RealPlace K → ℝ) :=
    { toFun := fun f w ↦
        if hw : w.place = w₀ then
          if hw₀_real : w₀.IsReal then
            -(∑ u : {u : InfinitePlace K // u ≠ w₀}, f u)
          else 0
        else f ⟨w.place, hw⟩
      map_add' := fun f g ↦ by
        ext w
        simp only [Pi.add_apply]
        split_ifs
        · rw [Finset.sum_add_distrib]
          ring
        · ring
        · rfl
      map_smul' := fun c f ↦ by
        ext w; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [← Finset.mul_sum, mul_neg]
        · ring
        · rfl }
  -- Because `v₀` is complex, `proj` is surjective onto `RealPlace K → ℝ`: either `w₀ = v₀`
  -- (so no real place equals `w₀`), or `v₀ ≠ w₀` serves as a slack coordinate absorbing `w₀`.
  have hproj_surj : Function.Surjective proj := by
    intro y
    by_cases hv₀ : v₀.place = w₀
    · have hw₀_not_real : ¬ w₀.IsReal := by
        rw [← hv₀, not_isReal_iff_isComplex]
        exact v₀.isComplex
      refine ⟨fun u ↦ if hu : u.1.IsReal then y ⟨u.1, hu⟩ else 0, ?_⟩
      ext w
      have hw_ne : w.place ≠ w₀ := fun h ↦ hw₀_not_real (h ▸ w.isReal)
      simp [proj, hw_ne, w.isReal]
    · let u₀ : {u : InfinitePlace K // u ≠ w₀} := ⟨v₀.place, hv₀⟩
      refine ⟨fun u ↦
        if hu : u.1.IsReal then y ⟨u.1, hu⟩
        else if u = u₀ then
          if hw₀_real : w₀.IsReal then
            -(y ⟨w₀, hw₀_real⟩ + ∑ w : {w : RealPlace K // w.place ≠ w₀}, y w.1)
          else 0
        else 0, ?_⟩
      ext w
      dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hw : w.place = w₀
      · have hw_real : w₀.IsReal := hw ▸ w.isReal
        have hw_eq : w = ⟨w₀, hw_real⟩ := RealPlace.ext hw
        simp only [hw_real, ↓reduceDIte, hw_eq]
        have hsum : (∑ u : {u : InfinitePlace K // u ≠ w₀},
            if hu : u.1.IsReal then y ⟨u.1, hu⟩
            else if u = u₀ then
              -(y ⟨w₀, hw_real⟩ + ∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1)
            else 0) =
            (∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1) +
              (-(y ⟨w₀, hw_real⟩ + ∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1)) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u₀)]
          have hnr : ¬ u₀.1.IsReal := not_isReal_iff_isComplex.mpr v₀.isComplex
          have hu₀_term : (if hu : u₀.1.IsReal then y ⟨u₀.1, hu⟩
              else if u₀ = u₀ then
                -(y ⟨w₀, hw_real⟩ + ∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1)
              else 0) =
              -(y ⟨w₀, hw_real⟩ + ∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1) := by
            simp [hnr]
          rw [hu₀_term]
          congr 1
          let e : {w' : RealPlace K // w'.place ≠ w₀} ≃
              {u : {u : InfinitePlace K // u ≠ w₀} // u.1.IsReal} :=
            { toFun := fun w' ↦ ⟨⟨w'.1.place, w'.2⟩, w'.1.isReal⟩
              invFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, u.1.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have hsub : (∑ u ∈ Finset.univ.erase u₀,
              if hu : u.1.IsReal then y ⟨u.1, hu⟩
              else if u = u₀ then
                -(y ⟨w₀, hw_real⟩ + ∑ w' : {w' : RealPlace K // w'.place ≠ w₀}, y w'.1)
              else 0) =
              ∑ u : {u : InfinitePlace K // u ≠ w₀},
                if hu : u.1.IsReal then y ⟨u.1, hu⟩ else 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u₀)]
            simp only [hnr, ↓reduceDIte, add_zero]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hne : u ≠ u₀ := Finset.ne_of_mem_erase hu
            split_ifs <;> rfl
          rw [hsub]
          have hfilter : (∑ u : {u : InfinitePlace K // u ≠ w₀},
              if hu : u.1.IsReal then y ⟨u.1, hu⟩ else 0) =
              ∑ u : {u : {u : InfinitePlace K // u ≠ w₀} // u.1.IsReal}, y ⟨u.1.1, u.2⟩ := by
            have hf : (∑ u : {u : InfinitePlace K // u ≠ w₀},
                if hu : u.1.IsReal then y ⟨u.1, hu⟩ else 0) =
                ∑ u ∈ Finset.univ.filter (fun u : {u : InfinitePlace K // u ≠ w₀} ↦ u.1.IsReal),
                  (if hu : u.1.IsReal then y ⟨u.1, hu⟩ else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : u.1.IsReal <;> simp [hu]
            rw [hf, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [u.2]
          rw [hfilter]
          exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        rw [hsum]; ring
      · simp [hw, w.isReal]
  have hproj_unit (u : (𝓞 K)ˣ) :
      proj (NumberField.Units.logEmbedding K (Additive.ofMul u)) =
        realLogMap K (Additive.ofMul u) := by
    ext w
    dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hw : w.place = w₀
    · have hw_real : w₀.IsReal := hw ▸ w.isReal
      simp only [hw, hw_real, ↓reduceDIte]
      rw [NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component u, hw_real.mult_eq_one]
      simp [realLogMap_apply, hw, w₀]
    · simp only [hw, ↓reduceDIte]
      rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, w.isReal.mult_eq_one]
      simp [realLogMap_apply]
  let S : Set (RealPlace K → ℝ) :=
    Set.range fun u : (𝓞 K)ˣ ↦ realLogMap K (Additive.ofMul (u ^ 2))
  have hspan_S : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy_top : y ∈ (⊤ : Submodule ℝ (NumberField.Units.dirichletUnitTheorem.logSpace K)).map
        proj := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hproj_surj]
      trivial
    rw [← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top K,
      Submodule.map_span] at hy_top
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx₁ hx₂ ↦ Submodule.add_mem _ hx₁ hx₂)
      (fun c _ _ hx ↦ Submodule.smul_mem _ c hx) hy_top
    rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
    let u : (𝓞 K)ˣ := Additive.toMul a
    have ha_eq : (NumberField.Units.logEmbedding K).toIntLinearMap a =
        NumberField.Units.logEmbedding K (Additive.ofMul u) := rfl
    rw [ha_eq, hproj_unit u]
    have hsq : (2⁻¹ : ℝ) • realLogMap K (Additive.ofMul (u ^ 2)) =
        realLogMap K (Additive.ofMul u) := by
      ext w
      have hpow : ((u ^ 2 : (𝓞 K)ˣ) : K) = (u : K) * (u : K) := by
        rw [sq, Units.val_mul]
        exact (algebraMap (𝓞 K) K).map_mul _ _
      simp only [Pi.smul_apply, smul_eq_mul, realLogMap_apply, hpow, map_mul,
        Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne']
      ring
    have hmem : realLogMap K (Additive.ofMul (u ^ 2)) ∈ Submodule.span ℝ S :=
      Submodule.subset_span ⟨u, rfl⟩
    rw [← hsq]
    exact Submodule.smul_mem (Submodule.span ℝ S) (2⁻¹ : ℝ) hmem
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℝ S
  let b : Module.Basis s ℝ (RealPlace K → ℝ) :=
    Module.Basis.mk hs_lin (by rw [Subtype.range_val, hs_span, hspan_S])
  have : Finite s := hs_lin.finite
  choose g hg using fun i : s ↦ hs_sub i.2
  have hg' (i : s) : realLogMap K (Additive.ofMul (g i ^ 2)) = b i := by
    rw [Module.Basis.mk_apply]
    exact hg i
  let U : Subgroup (𝓞 K)ˣ := Subgroup.closure (Set.range fun i : s ↦ g i ^ 2)
  have hU_pos : U ≤ totallyPositiveIntegerUnits := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact sq_mem_totallyPositiveIntegerUnits (g i)
  have hU_log : realLogSubmodule U = Submodule.span ℤ (Set.range b) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_realLogSubmodule.mp hx
      refine Subgroup.closure_induction ?_ (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ ?_)
        (fun u₁ _ h₁ ↦ ?_) hu
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, (hg' i).symm⟩
      · rw [ofMul_mul, map_add]
        exact Submodule.add_mem _ h₁ h₂
      · rw [ofMul_inv, map_neg]
        exact Submodule.neg_mem _ h₁
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_realLogSubmodule]
      exact ⟨g i ^ 2, Subgroup.subset_closure ⟨i, rfl⟩, hg' i⟩
  have hdisc : DiscreteTopology (realLogSubmodule U) := by
    rw [hU_log]
    infer_instance
  have hspan_U : Submodule.span ℝ (realLogSubmodule U : Set (RealPlace K → ℝ)) = ⊤ := by
    rw [hU_log]
    exact ZSpan.span_top b
  exact ⟨U, hs, hU_pos, hdisc, hspan_U⟩

/-! ### Semidirect product group `OTGroup` and Oeljeklaus–Toma complex manifold `otManifold` -/

/-- The Oeljeklaus–Toma group `𝓞 K ⋊ U` attached to a complex embedding choice `σ` and an
admissible subgroup `U ≤ (𝓞 K)ˣ` of totally positive integer units, acting affinely on
`otDomain K`. -/
@[ext]
structure OTGroup {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (_hadm : IsAdmissibleSubgroup U) where
  /-- Algebraic integer translation component in `𝓞 K`. -/
  trans : 𝓞 K
  /-- Multiplicative unit component in `U`. -/
  unit : U

section OTGroupAlgebra

variable {K : Type*} [Field K] [NumberField K]
  {σ : ComplexEmbeddingChoice K} {U : Subgroup (𝓞 K)ˣ} {hadm : IsAdmissibleSubgroup U}

instance instOneOTGroup : One (OTGroup σ hadm) :=
  ⟨⟨0, 1⟩⟩

instance instMulOTGroup : Mul (OTGroup σ hadm) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.trans + (g₁.unit.1 : 𝓞 K) * g₂.trans, g₁.unit * g₂.unit⟩⟩

instance instInvOTGroup : Inv (OTGroup σ hadm) :=
  ⟨fun g ↦ ⟨-((g.unit⁻¹.1 : (𝓞 K)ˣ) : 𝓞 K) * g.trans, g.unit⁻¹⟩⟩

@[simp, grind =]
theorem OTGroup.one_trans : (1 : OTGroup σ hadm).trans = 0 := rfl

@[simp, grind =]
theorem OTGroup.one_unit : (1 : OTGroup σ hadm).unit = 1 := rfl

@[simp, grind =]
theorem OTGroup.mul_trans (g₁ g₂ : OTGroup σ hadm) :
    (g₁ * g₂).trans = g₁.trans + (g₁.unit.1 : 𝓞 K) * g₂.trans := rfl

@[simp, grind =]
theorem OTGroup.mul_unit (g₁ g₂ : OTGroup σ hadm) :
    (g₁ * g₂).unit = g₁.unit * g₂.unit := rfl

@[simp, grind =]
theorem OTGroup.inv_trans (g : OTGroup σ hadm) :
    g⁻¹.trans = -((g.unit⁻¹.1 : (𝓞 K)ˣ) : 𝓞 K) * g.trans := rfl

@[simp, grind =]
theorem OTGroup.inv_unit (g : OTGroup σ hadm) :
    g⁻¹.unit = g.unit⁻¹ := rfl

instance instGroupOTGroup : Group (OTGroup σ hadm) where
  mul_assoc g₁ g₂ g₃ := by
    refine OTGroup.ext ?_ (mul_assoc _ _ _)
    simp only [OTGroup.mul_trans, OTGroup.mul_unit, Subgroup.coe_mul, Units.val_mul]
    ring
  one_mul g := OTGroup.ext (by simp) (one_mul _)
  mul_one g := OTGroup.ext (by simp) (mul_one _)
  inv_mul_cancel g := by
    refine OTGroup.ext ?_ (inv_mul_cancel _)
    simp only [OTGroup.mul_trans, OTGroup.inv_trans, OTGroup.inv_unit, OTGroup.one_trans]
    ring

/-- Homomorphism `U →* MulAut (Multiplicative (𝓞 K))` encoding multiplication by units on the
additive group of `𝓞 K`. -/
def unitMulAut (U : Subgroup (𝓞 K)ˣ) : U →* MulAut (Multiplicative (𝓞 K)) where
  toFun u :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((u.1 : 𝓞 K) * a.toAdd)
      invFun := fun a ↦ Multiplicative.ofAdd (((u⁻¹.1 : (𝓞 K)ˣ) : 𝓞 K) * a.toAdd)
      left_inv := fun a ↦ by
        apply Multiplicative.toAdd.injective
        change (((u⁻¹.1 : (𝓞 K)ˣ) : 𝓞 K) * ((u.1 : 𝓞 K) * a.toAdd)) = a.toAdd
        rw [← mul_assoc, ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun a ↦ by
        apply Multiplicative.toAdd.injective
        change ((u.1 : 𝓞 K) * (((u⁻¹.1 : (𝓞 K)ˣ) : 𝓞 K) * a.toAdd)) = a.toAdd
        rw [← mul_assoc, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, one_mul]
      map_mul' := fun a₁ a₂ ↦ by
        apply Multiplicative.toAdd.injective
        change (u.1 : 𝓞 K) * (a₁.toAdd + a₂.toAdd) =
          (u.1 : 𝓞 K) * a₁.toAdd + (u.1 : 𝓞 K) * a₂.toAdd
        exact mul_add _ _ _ }
  map_one' := by
    refine MulEquiv.ext fun a ↦ Multiplicative.toAdd.injective ?_
    exact one_mul a.toAdd
  map_mul' u₁ u₂ := by
    refine MulEquiv.ext fun a ↦ Multiplicative.toAdd.injective ?_
    exact mul_assoc ((u₁.1 : (𝓞 K)ˣ) : 𝓞 K) ((u₂.1 : (𝓞 K)ˣ) : 𝓞 K) a.toAdd

/-- Group isomorphism `OTGroup σ hadm ≃* (Multiplicative (𝓞 K) ⋊[unitMulAut U] U)`. -/
def OTGroup.mulEquivSemidirectProduct :
    OTGroup σ hadm ≃* (Multiplicative (𝓞 K) ⋊[unitMulAut U] U) where
  toFun g := ⟨Multiplicative.ofAdd g.trans, g.unit⟩
  invFun s := ⟨s.left.toAdd, s.right⟩
  left_inv _ := OTGroup.ext rfl rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Ambient complex-affine action of `OTGroup σ hadm` on `otModelSpace K`. -/
def OTGroup.modelAct (g : OTGroup σ hadm) (p : otModelSpace K) : otModelSpace K :=
  (fun w ↦ (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K) : ℂ) * p.1 w + (realEmb w (g.trans : K) : ℂ),
   fun v ↦ σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * p.2 v + σ.emb v (g.trans : K))

/-- `OTGroup.modelAct g` preserves `otDomain K`. -/
theorem OTGroup.modelAct_mem_otDomain (g : OTGroup σ hadm) {p : otModelSpace K}
    (hp : p ∈ otDomain K) : g.modelAct p ∈ otDomain K := by
  rw [mem_otDomain] at hp ⊢
  intro w
  dsimp only [OTGroup.modelAct]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  exact mul_pos (realEmb_pos_of_isTotallyPositive
    (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive g.unit.2)) w) (hp w)

/-- Scalar multiplication of `OTGroup σ hadm` on `otDomain K`. -/
def OTGroup.smulDomain (g : OTGroup σ hadm) (p : otDomain K) : otDomain K :=
  ⟨g.modelAct p.1, g.modelAct_mem_otDomain p.2⟩

instance instSMulOTGroup : SMul (OTGroup σ hadm) (otDomain K) :=
  ⟨OTGroup.smulDomain⟩

/-- First-factor evaluation of `g • p` on `otDomain K`. -/
@[simp, grind =]
theorem OTGroup.coe_smul_fst (g : OTGroup σ hadm) (p : otDomain K) (w : RealPlace K) :
    ((g • p : otDomain K) : otModelSpace K).1 w =
      (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K) : ℂ) * p.1.1 w + (realEmb w (g.trans : K) : ℂ) :=
  rfl

/-- Second-factor evaluation of `g • p` on `otDomain K`. -/
@[simp, grind =]
theorem OTGroup.coe_smul_snd (g : OTGroup σ hadm) (p : otDomain K) (v : ComplexPlace K) :
    ((g • p : otDomain K) : otModelSpace K).2 v =
      σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * p.1.2 v + σ.emb v (g.trans : K) :=
  rfl

instance instMulActionOTGroup : MulAction (OTGroup σ hadm) (otDomain K) where
  smul := (· • ·)
  one_smul p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · funext i
      rw [OTGroup.coe_smul_fst, OTGroup.one_unit, OTGroup.one_trans]
      simp
    · funext i
      rw [OTGroup.coe_smul_snd, OTGroup.one_unit, OTGroup.one_trans]
      simp
  mul_smul g₁ g₂ p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · funext i
      rw [OTGroup.coe_smul_fst, OTGroup.coe_smul_fst, OTGroup.coe_smul_fst,
        OTGroup.mul_trans, OTGroup.mul_unit, Subgroup.coe_mul, Units.val_mul]
      push_cast
      simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · funext i
      rw [OTGroup.coe_smul_snd, OTGroup.coe_smul_snd, OTGroup.coe_smul_snd,
        OTGroup.mul_trans, OTGroup.mul_unit, Subgroup.coe_mul, Units.val_mul]
      push_cast
      simp only [map_add, map_mul]
      ring

instance instContMDiffConstSMulComplexOTGroup (n : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ, otModelSpace K) n (OTGroup σ hadm) (otDomain K) where
  contMDiff_const_smul g := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (otDomain K)]
    have hcomp : Subtype.val ∘ (fun p : otDomain K ↦ g • p) = g.modelAct ∘ Subtype.val := by
      funext p
      exact Prod.ext (funext fun w ↦ OTGroup.coe_smul_fst g p w)
        (funext fun v ↦ OTGroup.coe_smul_snd g p v)
    rw [hcomp]
    have hcd : ContDiff ℂ n (g.modelAct : otModelSpace K → otModelSpace K) := by
      rw [show (g.modelAct : otModelSpace K → otModelSpace K) = fun p ↦
          (fun w ↦ (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K) : ℂ) * p.1 w +
            (realEmb w (g.trans : K) : ℂ),
           fun v ↦ σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * p.2 v +
            σ.emb v (g.trans : K)) from rfl]
      fun_prop
    exact hcd.contMDiff.comp contMDiff_subtype_val

instance instContMDiffConstSMulRealOTGroup (n : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℝ, otModelSpace K) n (OTGroup σ hadm) (otDomain K) :=
  ContMDiffConstSMul.restrictScalars ℝ
    (inferInstance : ContMDiffConstSMul 𝓘(ℂ, otModelSpace K) n (OTGroup σ hadm) (otDomain K))

instance instContinuousConstSMulOTGroup :
    ContinuousConstSMul (OTGroup σ hadm) (otDomain K) where
  continuous_const_smul g :=
    (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) (n := ∞) g).continuous

/-- The action of `OTGroup σ hadm` on `otDomain K` is free (`IsCancelSMul`). -/
instance instIsCancelSMulOTGroup : IsCancelSMul (OTGroup σ hadm) (otDomain K) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g p hgp ↦ ?_
  obtain ⟨w₀⟩ := hadm.nonempty_realPlace
  have hfst : ((g • p : otDomain K) : otModelSpace K).1 w₀ = p.1.1 w₀ :=
    congrFun (congrArg Prod.fst (congrArg Subtype.val hgp)) w₀
  rw [OTGroup.coe_smul_fst] at hfst
  have him := congrArg Complex.im hfst
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at him
  have hu_one_emb : realEmb w₀ ((g.unit.1 : (𝓞 K)ˣ) : K) = 1 :=
    mul_right_cancel₀ (im_pos_of_otDomain p w₀).ne' (him.trans (one_mul _).symm)
  have hu_K : ((g.unit.1 : (𝓞 K)ˣ) : K) = 1 :=
    (realEmb w₀).injective (hu_one_emb.trans (map_one _).symm)
  have hu_eq : g.unit = 1 := Subtype.ext (Units.ext (RingOfIntegers.ext hu_K))
  have hre := congrArg Complex.re hfst
  rw [hu_one_emb] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, one_mul,
    zero_mul, sub_zero, add_eq_left] at hre
  have ha_K : (g.trans : K) = 0 :=
    (realEmb w₀).injective (hre.trans (map_zero _).symm)
  have ha_eq : g.trans = 0 := RingOfIntegers.ext ha_K
  exact OTGroup.ext (ha_eq.trans OTGroup.one_trans.symm) (hu_eq.trans OTGroup.one_unit.symm)

/-- Continuous `ℝ`-linear isomorphism between the translation coordinate space
`(RealPlace K → ℝ) × (ComplexPlace K → ℂ)` associated to `σ` and Mathlib's `mixedSpace K`,
applying complex conjugation on complex places where `σ.emb v ≠ v.place.embedding`. -/
def translationEquivMixedSpace (σ : ComplexEmbeddingChoice K) :
    ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace K := by
  classical
  let eR : (RealPlace K → ℝ) ≃L[ℝ] ({w : InfinitePlace K // w.IsReal} → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (RealPlace.equivSubtype K)
  let cMap (v : ComplexPlace K) : ℂ ≃L[ℝ] ℂ :=
    if σ.emb v = v.place.embedding then ContinuousLinearEquiv.refl ℝ ℂ
    else Complex.conjCLE
  let eC₁ : (ComplexPlace K → ℂ) ≃L[ℝ] (ComplexPlace K → ℂ) :=
    ContinuousLinearEquiv.piCongrRight cMap
  let eC₂ : (ComplexPlace K → ℂ) ≃L[ℝ] ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℂ) (ComplexPlace.equivSubtype K)
  exact eR.prodCongr (eC₁.trans eC₂)

omit [NumberField K] in
/-- `translationEquivMixedSpace σ` intertwines the `(σ, realEmb)` embedding of `x : K` with
`NumberField.mixedEmbedding K x`. -/
theorem translationEquivMixedSpace_apply_coe (σ : ComplexEmbeddingChoice K) (x : K) :
    translationEquivMixedSpace σ (fun w ↦ realEmb w x, fun v ↦ σ.emb v x) =
      NumberField.mixedEmbedding K x := by
  classical
  refine (translationEquivMixedSpace σ).symm.injective ?_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · funext w
    rw [translationEquivMixedSpace]
    dsimp only [ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      Prod.map_fst]
    change (Equiv.piCongrLeft (fun _ ↦ ℝ) (RealPlace.equivSubtype K)).symm
        (NumberField.mixedEmbedding K x).1 w = realEmb w x
    rw [Equiv.piCongrLeft_symm_apply]
    simp [RealPlace.equivSubtype, realEmb_def]
  · funext v
    rw [translationEquivMixedSpace]
    dsimp only [ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      Prod.map_snd, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply]
    have hpi : (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℂ)
        (ComplexPlace.equivSubtype K)).symm (NumberField.mixedEmbedding K x).2 v =
        v.place.embedding x := by
      change (Equiv.piCongrLeft (fun _ ↦ ℂ) (ComplexPlace.equivSubtype K)).symm
          (NumberField.mixedEmbedding K x).2 v = v.place.embedding x
      rw [Equiv.piCongrLeft_symm_apply]
      simp [ComplexPlace.equivSubtype]
    rw [hpi]
    by_cases hv : σ.emb v = v.place.embedding
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hconj := (σ.emb_eq_or_eq_conjugate v).resolve_left hv
      rw [hconj, ComplexEmbedding.conjugate_coe_eq]
      rfl

/-- Canonical `ℝ`-basis of `(RealPlace K → ℝ) × (ComplexPlace K → ℂ)` whose `ℤ`-span is the
embedded ring of integers `𝓞 K` under `(realEmb, σ.emb)`. -/
def translationBasis (σ : ComplexEmbeddingChoice K) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ
      ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) :=
  (NumberField.mixedEmbedding.latticeBasis K).map (translationEquivMixedSpace σ).symm.toLinearEquiv

/-- Basis evaluation formula for `translationBasis σ` on `NumberField.integralBasis K i`. -/
@[simp, grind =]
theorem translationBasis_apply (σ : ComplexEmbeddingChoice K)
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    translationBasis σ i =
      (fun w ↦ realEmb w (NumberField.integralBasis K i),
       fun v ↦ σ.emb v (NumberField.integralBasis K i)) := by
  rw [translationBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    NumberField.mixedEmbedding.latticeBasis_apply, ← translationEquivMixedSpace_apply_coe σ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Coordinates in `translationBasis σ` of the embedded element `x : K` coincide with its rational
coordinates in `NumberField.integralBasis K`. -/
theorem translationBasis_repr_apply (σ : ComplexEmbeddingChoice K) (x : K)
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (translationBasis σ).repr (fun w ↦ realEmb w x, fun v ↦ σ.emb v x) i =
      (NumberField.integralBasis K).repr x i := by
  have heq : ((translationEquivMixedSpace σ).symm.toLinearEquiv).symm
      (fun w ↦ realEmb w x, fun v ↦ σ.emb v x) = NumberField.mixedEmbedding K x :=
    translationEquivMixedSpace_apply_coe σ x
  rw [translationBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, heq,
    NumberField.mixedEmbedding.latticeBasis_repr_apply]

/-- The image of `𝓞 K` in `(RealPlace K → ℝ) × (ComplexPlace K → ℂ)` under `(realEmb, σ.emb)`,
realized as the `ℤ`-span of `translationBasis σ`. -/
abbrev translationSubmodule (σ : ComplexEmbeddingChoice K) :
    Submodule ℤ ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) :=
  Submodule.span ℤ (Set.range (translationBasis σ))

/-- Membership in `translationSubmodule σ` is equivalent to coming from `a : 𝓞 K`. -/
theorem mem_translationSubmodule_iff (σ : ComplexEmbeddingChoice K)
    {z : (RealPlace K → ℝ) × (ComplexPlace K → ℂ)} :
    z ∈ translationSubmodule σ ↔
      ∃ a : 𝓞 K, (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) = z := by
  let e := (translationEquivMixedSpace σ).symm.toLinearEquiv.restrictScalars ℤ
  have hrange : Set.range (translationBasis σ) =
      e '' Set.range (NumberField.mixedEmbedding.latticeBasis K) := by
    rw [← Set.range_comp]
    rfl
  rw [translationSubmodule, hrange, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
    NumberField.mixedEmbedding.span_latticeBasis, Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hy
    refine ⟨a, ?_⟩
    have he : e.toLinearMap
        (((NumberField.mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap a) =
        (translationEquivMixedSpace σ).symm (NumberField.mixedEmbedding K (a : K)) := rfl
    rw [← hyz, he, ← translationEquivMixedSpace_apply_coe σ (a : K),
      ContinuousLinearEquiv.symm_apply_apply]
  · refine ⟨NumberField.mixedEmbedding K (a : K), ⟨a, rfl⟩, ?_⟩
    have he : e.toLinearMap (NumberField.mixedEmbedding K (a : K)) =
        (translationEquivMixedSpace σ).symm (NumberField.mixedEmbedding K (a : K)) := rfl
    rw [he, ← translationEquivMixedSpace_apply_coe σ (a : K),
      ContinuousLinearEquiv.symm_apply_apply, ha]

/-- Action of `OTGroup σ hadm` on `otLogSpace K` conjugate via `otLogDiffeomorph K` to the action
on `otDomain K`. -/
private def logAct (g : OTGroup σ hadm) (q : otLogSpace K) : otLogSpace K :=
  (q.1 + realLogMap K (Additive.ofMul (g.unit.1 : (𝓞 K)ˣ)),
   (fun w ↦ realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K) * q.2.1 w + realEmb w (g.trans : K),
    fun v ↦ σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * q.2.2 v + σ.emb v (g.trans : K)))

private theorem otLogDiffeomorph_symm_smul (g : OTGroup σ hadm) (p : otDomain K) :
    (otLogDiffeomorph K).symm (g • p) = logAct g ((otLogDiffeomorph K).symm p) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [otLogDiffeomorph_symm_apply, logAct, Pi.add_apply, OTGroup.coe_smul_fst,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      realLogMap_apply_of_totallyPositive (hadm.le_totallyPositive g.unit.2) i]
    rw [Real.log_mul
      (realEmb_pos_of_isTotallyPositive
        (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive g.unit.2)) i).ne'
      (im_pos_of_otDomain p i).ne', add_comm]
  · funext i
    simp only [otLogDiffeomorph_symm_apply, logAct, OTGroup.coe_smul_fst, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · funext i
    simp only [otLogDiffeomorph_symm_apply, logAct, OTGroup.coe_smul_snd]

/-- `OTGroup σ hadm` acts properly discontinuously on `otDomain K`. -/
instance instProperlyDiscontinuousSMulOTGroup :
    ProperlyDiscontinuousSMul (OTGroup σ hadm) (otDomain K) where
  finite_disjoint_inter_image {K₁ K₂} hK₁ hK₂ := by
    classical
    let _ : DiscreteTopology (realLogSubmodule U) := hadm.discrete_realLogSubmodule
    let φ := (otLogDiffeomorph K).symm
    have hφ_cont : Continuous φ := (otLogDiffeomorph K).symm.continuous
    obtain ⟨R₁, hR₁⟩ := (hK₁.image hφ_cont).isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := (hK₂.image hφ_cont).isBounded.subset_closedBall 0
    let B_log : Set (RealPlace K → ℝ) := Metric.closedBall 0 (|R₁| + |R₂|)
    have hfin_log : (B_log ∩ (realLogSubmodule U : Set (RealPlace K → ℝ))).Finite := by
      change (B_log ∩ (realLogSubmodule U).toAddSubgroup).Finite
      have : DiscreteTopology (realLogSubmodule U).toAddSubgroup :=
        hadm.discrete_realLogSubmodule
      exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
    let S_U : Set U := {u : U | realLogMap K (Additive.ofMul (u : (𝓞 K)ˣ)) ∈ B_log}
    have hfin_U : S_U.Finite := by
      refine Set.Finite.of_finite_image (f := fun u : U ↦
          (⟨realLogMap K (Additive.ofMul (u : (𝓞 K)ˣ)),
            mem_realLogSubmodule.mpr ⟨u, u.2, rfl⟩⟩ : realLogSubmodule U)) ?_ ?_
      · refine Set.Finite.of_finite_image (f := Subtype.val) (hfin_log.subset ?_)
          Subtype.val_injective.injOn
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨hu, mem_realLogSubmodule.mpr ⟨u, u.2, rfl⟩⟩
      · intro u₁ _ u₂ _ heq
        exact Additive.ofMul.injective
          (injective_realLogRestrict hadm.nrRealPlaces_pos hadm.le_totallyPositive heq)
    let transMap : 𝓞 K → ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) :=
      fun a ↦ (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))
    have htrans_inj : Function.Injective transMap := by
      intro a₁ a₂ h
      obtain ⟨w₀⟩ := hadm.nonempty_realPlace
      have hw₀ := congrFun (congrArg Prod.fst h) w₀
      exact RingOfIntegers.ext ((realEmb w₀).injective hw₀)
    let S_a (u : U) : Set (𝓞 K) :=
      {a : 𝓞 K | ‖transMap a‖ ≤ |R₂| +
        max (‖fun w : RealPlace K ↦ realEmb w ((u : (𝓞 K)ˣ) : K)‖)
          (‖fun v : ComplexPlace K ↦ σ.emb v ((u : (𝓞 K)ˣ) : K)‖) * |R₁|}
    have hfin_a (u : U) : (S_a u).Finite := by
      set M_u := |R₂| +
        max (‖fun w : RealPlace K ↦ realEmb w ((u : (𝓞 K)ˣ) : K)‖)
          (‖fun v : ComplexPlace K ↦ σ.emb v ((u : (𝓞 K)ˣ) : K)‖) * |R₁|
      let B_T : Set ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) := Metric.closedBall 0 M_u
      have hfin_lat : (B_T ∩ (translationSubmodule σ : Set _)).Finite := by
        change (B_T ∩ ((translationSubmodule σ).toAddSubgroup : Set _)).Finite
        have : DiscreteTopology (translationSubmodule σ).toAddSubgroup :=
          inferInstanceAs (DiscreteTopology (translationSubmodule σ))
        exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
          Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
      refine Set.Finite.of_finite_image (f := transMap) (hfin_lat.subset ?_) htrans_inj.injOn
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨mem_closedBall_zero_iff.mpr ha, (mem_translationSubmodule_iff σ).mpr ⟨a, rfl⟩⟩
    let BigSet : Set (OTGroup σ hadm) :=
      ⋃ u ∈ S_U, (fun a : 𝓞 K ↦ (⟨a, u⟩ : OTGroup σ hadm)) '' S_a u
    have hfin_Big : BigSet.Finite := hfin_U.biUnion fun u _ ↦ (hfin_a u).image _
    refine hfin_Big.subset fun g hg ↦ ?_
    obtain ⟨_, ⟨p, hp₁, rfl⟩, hp₂⟩ := hg
    have hq₁ : ‖φ p‖ ≤ |R₁| :=
      (mem_closedBall_zero_iff.mp (hR₁ ⟨p, hp₁, rfl⟩)).trans (le_abs_self R₁)
    have hq₂ : ‖φ (g • p)‖ ≤ |R₂| :=
      (mem_closedBall_zero_iff.mp (hR₂ ⟨g • p, hp₂, rfl⟩)).trans (le_abs_self R₂)
    have hact : φ (g • p) = logAct g (φ p) := otLogDiffeomorph_symm_smul g p
    have hu_mem : g.unit ∈ S_U := by
      change realLogMap K (Additive.ofMul (g.unit : (𝓞 K)ˣ)) ∈ B_log
      rw [mem_closedBall_zero_iff]
      have heq : realLogMap K (Additive.ofMul (g.unit : (𝓞 K)ˣ)) = (φ (g • p)).1 - (φ p).1 := by
        rw [hact]
        exact (add_sub_cancel_left (φ p).1 _).symm
      rw [heq]
      calc
        ‖(φ (g • p)).1 - (φ p).1‖ ≤ ‖(φ (g • p)).1‖ + ‖(φ p).1‖ := norm_sub_le _ _
        _ ≤ ‖φ (g • p)‖ + ‖φ p‖ := add_le_add (norm_fst_le _) (norm_fst_le _)
        _ ≤ |R₂| + |R₁| := add_le_add hq₂ hq₁
        _ = |R₁| + |R₂| := add_comm _ _
    have ha_mem : g.trans ∈ S_a g.unit := by
      change ‖transMap g.trans‖ ≤ _
      set C_u := max (‖fun w : RealPlace K ↦ realEmb w ((g.unit : (𝓞 K)ˣ) : K)‖)
        (‖fun v : ComplexPlace K ↦ σ.emb v ((g.unit : (𝓞 K)ˣ) : K)‖)
      have hmul_bound : ‖(fun w ↦ realEmb w ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.1 w,
          fun v ↦ σ.emb v ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.2 v)‖ ≤ C_u * |R₁| := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans (le_max_left _ _))
            (abs_nonneg R₁))).mpr fun w ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ((norm_le_pi_norm
            (fun w' ↦ realEmb w' ((g.unit : (𝓞 K)ˣ) : K)) w).trans (le_max_left _ _)) ?_
            (abs_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
          exact (norm_le_pi_norm (φ p).2.1 w).trans ((norm_fst_le _).trans
            ((norm_snd_le _).trans hq₁))
        · refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans (le_max_left _ _))
            (abs_nonneg R₁))).mpr fun v ↦ ?_
          rw [norm_mul]
          refine mul_le_mul ((norm_le_pi_norm
            (fun v' ↦ σ.emb v' ((g.unit : (𝓞 K)ˣ) : K)) v).trans (le_max_right _ _)) ?_
            (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
          exact (norm_le_pi_norm (φ p).2.2 v).trans ((norm_snd_le _).trans
            ((norm_snd_le _).trans hq₁))
      have heq : transMap g.trans = (φ (g • p)).2 -
          (fun w ↦ realEmb w ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.1 w,
           fun v ↦ σ.emb v ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.2 v) := by
        rw [hact]
        ext i <;> simp [transMap, logAct]
      rw [heq]
      calc
        ‖(φ (g • p)).2 - _‖ ≤ ‖(φ (g • p)).2‖ +
            ‖(fun w ↦ realEmb w ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.1 w,
              fun v ↦ σ.emb v ((g.unit : (𝓞 K)ˣ) : K) * (φ p).2.2 v)‖ := norm_sub_le _ _
        _ ≤ |R₂| + C_u * |R₁| := add_le_add ((norm_snd_le _).trans hq₂) hmul_bound
    exact Set.mem_biUnion hu_mem ⟨g.trans, ha_mem, by ext <;> rfl⟩

/-- **Oeljeklaus–Toma manifold** `X(K, U)` attached to a complex embedding choice `σ` and an
admissible subgroup `U ≤ (𝓞 K)ˣ` of totally positive integer units, defined as the orbit quotient
`MulAction.orbitRel.Quotient (OTGroup σ hadm) (otDomain K)`. -/
abbrev otManifold (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :=
  MulAction.orbitRel.Quotient (OTGroup σ hadm) (otDomain K)

/-- The canonical quotient projection `otDomain K → otManifold σ hadm` is a smooth local
biholomorphism. -/
theorem isLocalDiffeomorph_quotientMk_otManifold (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    IsLocalDiffeomorph 𝓘(ℂ, otModelSpace K) 𝓘(ℂ, otModelSpace K) ∞
      (Quotient.mk (MulAction.orbitRel (OTGroup σ hadm) (otDomain K))) :=
  TauCeti.isLocalDiffeomorph_quotientMk

instance instConnectedSpaceOtManifold (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    ConnectedSpace (otManifold σ hadm) :=
  Quotient.mk_surjective.connectedSpace
    (continuous_quot_mk (r := (MulAction.orbitRel (OTGroup σ hadm) (otDomain K)).r))

/-- **Compactness of Oeljeklaus–Toma manifolds** (Oeljeklaus–Toma 2005, Section 1): for every
admissible subgroup `U ≤ (𝓞 K)ˣ`, the quotient `otManifold σ hadm` is compact. -/
instance instCompactSpaceOtManifold (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    CompactSpace (otManifold σ hadm) := by
  classical
  let _ : DiscreteTopology (realLogSubmodule U) := hadm.discrete_realLogSubmodule
  have : IsZLattice ℝ (realLogSubmodule U) := hadm.isZLattice_realLogSubmodule
  obtain ⟨ι_U, _, _, b_U, hb_U⟩ := ZLattice.exists_basis_span_eq ℝ (realLogSubmodule U)
  let b_T := translationBasis σ
  let K_U : Set (RealPlace K → ℝ) := (b_U.parallelepiped : Set (RealPlace K → ℝ))
  let K_T : Set ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) :=
    (b_T.parallelepiped : Set ((RealPlace K → ℝ) × (ComplexPlace K → ℂ)))
  have hK_U_cpt : IsCompact K_U := b_U.parallelepiped.isCompact
  have hK_T_cpt : IsCompact K_T := b_T.parallelepiped.isCompact
  let K_prod : Set (otLogSpace K) := K_U ×ˢ K_T
  have hK_prod_cpt : IsCompact K_prod := hK_U_cpt.prod hK_T_cpt
  let sRel := MulAction.orbitRel (OTGroup σ hadm) (otDomain K)
  let π : otDomain K → Quotient sRel := Quotient.mk sRel
  have hπ_cont : Continuous π := continuous_quot_mk (r := sRel.r)
  have hcov : (Set.univ : Set (Quotient sRel)) ⊆
      (fun q : otLogSpace K ↦ π (otLogDiffeomorph K q)) '' K_prod := by
    rintro q -
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    let y₀ := ((otLogDiffeomorph K).symm p).1
    have hfloor_U : (ZSpan.floor b_U y₀ : RealPlace K → ℝ) ∈ realLogSubmodule U := by
      rw [← hb_U]
      exact (ZSpan.floor b_U y₀).2
    obtain ⟨u, hu, hu_log⟩ := mem_realLogSubmodule.mp hfloor_U
    let u_inv : U := ⟨u, hu⟩⁻¹
    let g_u : OTGroup σ hadm := ⟨0, u_inv⟩
    let p₁ : otDomain K := g_u • p
    have hp₁_fst : ((otLogDiffeomorph K).symm p₁).1 ∈ K_U := by
      rw [otLogDiffeomorph_symm_smul]
      change y₀ + realLogMap K (Additive.ofMul ((u_inv : (𝓞 K)ˣ))) ∈ K_U
      have hneg : realLogMap K (Additive.ofMul (u_inv : (𝓞 K)ˣ)) = -ZSpan.floor b_U y₀ := by
        rw [Subgroup.coe_inv, ofMul_inv, map_neg, hu_log]
      rw [hneg, ← sub_eq_add_neg, ← ZSpan.fract_apply]
      exact ZSpan.fundamentalDomain_subset_parallelepiped b_U
        (ZSpan.fract_mem_fundamentalDomain b_U y₀)
    let x₁ := ((otLogDiffeomorph K).symm p₁).2
    let z_T : (RealPlace K → ℝ) × (ComplexPlace K → ℂ) := (ZSpan.floor b_T x₁).1
    have hfloor_T : z_T ∈ translationSubmodule σ := (ZSpan.floor b_T x₁).2
    obtain ⟨a, ha⟩ := (mem_translationSubmodule_iff σ).mp hfloor_T
    let g_trans : OTGroup σ hadm := ⟨-a, 1⟩
    let p₂ : otDomain K := g_trans • p₁
    have hp₂_fst : ((otLogDiffeomorph K).symm p₂).1 ∈ K_U := by
      rw [otLogDiffeomorph_symm_smul]
      simpa [logAct, g_trans] using hp₁_fst
    have hp₂_snd : ((otLogDiffeomorph K).symm p₂).2 ∈ K_T := by
      rw [otLogDiffeomorph_symm_smul]
      have hact2 : (logAct g_trans ((otLogDiffeomorph K).symm p₁)).2 = x₁ - z_T := by
        refine Prod.ext ?_ ?_
        · funext i
          have ha1 : realEmb i (a : K) = z_T.1 i := congrFun (congrArg Prod.fst ha) i
          simp [logAct, g_trans, x₁, ha1, sub_eq_add_neg]
        · funext i
          have ha2 : σ.emb i (a : K) = z_T.2 i := congrFun (congrArg Prod.snd ha) i
          simp [logAct, g_trans, x₁, ha2, sub_eq_add_neg]
      rw [hact2, show x₁ - z_T = ZSpan.fract b_T x₁ from rfl]
      exact ZSpan.fundamentalDomain_subset_parallelepiped b_T
        (ZSpan.fract_mem_fundamentalDomain b_T x₁)
    refine ⟨(otLogDiffeomorph K).symm p₂, ⟨hp₂_fst, hp₂_snd⟩, ?_⟩
    have hφ : otLogDiffeomorph K ((otLogDiffeomorph K).symm p₂) = p₂ :=
      (otLogDiffeomorph K).apply_symm_apply p₂
    have horb : π p₂ = π p := by
      have hp₂_eq : p₂ = (g_trans * g_u) • p := (mul_smul g_trans g_u p).symm
      rw [hp₂_eq]
      exact Quotient.sound (s := sRel) ⟨g_trans * g_u, rfl⟩
    exact (congrArg π hφ).trans horb
  have hcpt_img : IsCompact ((fun q : otLogSpace K ↦ π (otLogDiffeomorph K q)) '' K_prod) :=
    hK_prod_cpt.image (hπ_cont.comp (otLogDiffeomorph K).continuous)
  exact ⟨hcpt_img.of_isClosed_subset isClosed_univ hcov⟩

end OTGroupAlgebra

/-! ### Non-vacuity witness on the cubic field of discriminant `-23` -/

/-- Non-vacuity witness: for the cubic field `K` generated by a root `θ` of `X³ - X² + 1`
(signature `(s, t) = (1, 1)` and discriminant `-23`), there exists an admissible unit subgroup `U`
such that `otManifold (defaultComplexEmbeddingChoice K) hadm` is a nonempty, Hausdorff, compact,
connected `2`-dimensional complex manifold. -/
theorem exists_otManifold_cubic23 {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ (U : Subgroup (𝓞 K)ˣ) (hadm : IsAdmissibleSubgroup U),
      Module.finrank ℂ (otModelSpace K) = 2 ∧
      Module.finrank ℤ (Additive U) = 1 ∧
      Nonempty (otManifold (defaultComplexEmbeddingChoice K) hadm) ∧
      T2Space (otManifold (defaultComplexEmbeddingChoice K) hadm) ∧
      CompactSpace (otManifold (defaultComplexEmbeddingChoice K) hadm) ∧
      ConnectedSpace (otManifold (defaultComplexEmbeddingChoice K) hadm) := by
  have hs : nrRealPlaces K = 1 := TauCeti.NumberField.Cubic23.nrRealPlaces_eq_one hmin hgen
  have ht : nrComplexPlaces K = 1 := TauCeti.NumberField.Cubic23.nrComplexPlaces_eq_one hmin hgen
  obtain ⟨U, hadm⟩ := exists_isAdmissibleSubgroup (K := K) (by omega) (by omega)
  refine ⟨U, hadm, ?_, ?_, ⟨Quotient.mk _ (otDomainBasepoint K)⟩,
    inferInstance, inferInstance, inferInstance⟩
  · rw [finrank_complex_otModelSpace, hs, ht]
  · rw [hadm.finrank_additive, hs]

end OeljeklausToma
