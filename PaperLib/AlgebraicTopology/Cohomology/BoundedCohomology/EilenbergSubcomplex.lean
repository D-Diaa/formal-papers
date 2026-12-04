module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Simplicial
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Eilenberg Subcomplexes and Bounded Cohomology Invariance

For a simplicial set `X`, a basepoint `x₀ : X _⦋0⦌`, and a connectivity cutoff `k : ℕ`, the
`k`-th Eilenberg subcomplex `Eil_k(X, x₀) ⊆ X` consists of all simplices whose faces of dimension
strictly less than `k` are degenerate at `x₀`.

When `X` is a Kan complex:
1. `Eil_k(X, x₀)` is again a Kan complex.
2. If `X` is path-connected to `x₀` and `π_j(X, x₀)` is trivial for all `1 ≤ j < k`, then
   `Eil_k(X, x₀) ↪ X` is a strong simplicial deformation retract, inducing an isomorphism on
   bounded simplicial cohomology `H_b^n(X; ℝ) ≅ H_b^n(Eil_k(X, x₀); ℝ)`.
3. In particular, when `k = n + 1` (`n ≥ 1`), every simplex of `Eil_{n+1}(X, x₀)` in degrees
   `≤ n` is unique, whence `H_b^n(Eil_{n+1}(X, x₀); ℝ) = 0`.

## References

* J. P. May, *Simplicial Objects in Algebraic Topology*, University of Chicago Press, 1967,
  Chapter II, §8 (Eilenberg subcomplexes).
* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99, §3.1.
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, AMS, 2017,
  Chapter 7.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open HomotopicalAlgebra
open scoped Simplicial

universe u

namespace PaperLib.BoundedCohomology

section EilenbergSubcomplex

variable {X : SSet.{u}} (x₀ : X _⦋0⦌)

/-- The `k`-th Eilenberg subcomplex of `X` at `x₀`: simplices whose faces of dimension `< k`
all lie in the constant subcomplex `Subcomplex.ofSimplex x₀`. -/
def eilenbergSubcomplex (X : SSet.{u}) (x₀ : X _⦋0⦌) (k : ℕ) : X.Subcomplex where
  obj m := Set.ofPred fun σ ↦ ∀ (j : ℕ), j < k → ∀ (u : ⦋j⦌ ⟶ m.unop),
    X.map u.op σ ∈ (SSet.Subcomplex.ofSimplex x₀).obj (op ⦋j⦌)
  map {m m'} f σ hσ := by
    intro j hj u
    have h := hσ j hj (u ≫ f.unop)
    rw [op_comp, Functor.map_comp] at h
    exact h

/-- Membership characterization for `eilenbergSubcomplex`. -/
theorem mem_eilenbergSubcomplex_iff {k : ℕ} {m : SimplexCategoryᵒᵖ} (σ : X.obj m) :
    σ ∈ (eilenbergSubcomplex X x₀ k).obj m ↔
      ∀ (j : ℕ), j < k → ∀ (u : ⦋j⦌ ⟶ m.unop),
        X.map u.op σ ∈ (SSet.Subcomplex.ofSimplex x₀).obj (op ⦋j⦌) :=
  Iff.rfl

/-- Every simplex of `Subcomplex.ofSimplex x₀` belongs to `eilenbergSubcomplex X x₀ k`. -/
theorem ofSimplex_le_eilenbergSubcomplex (k : ℕ) :
    SSet.Subcomplex.ofSimplex x₀ ≤ eilenbergSubcomplex X x₀ k := by
  intro m σ hσ j _ u
  exact (SSet.Subcomplex.ofSimplex x₀).map u.op hσ

/-- The basepoint `x₀` lies in `eilenbergSubcomplex X x₀ k`. -/
theorem mem_eilenbergSubcomplex_basepoint (k : ℕ) :
    x₀ ∈ (eilenbergSubcomplex X x₀ k).obj (op ⦋0⦌) :=
  ofSimplex_le_eilenbergSubcomplex x₀ k _ (SSet.Subcomplex.mem_ofSimplex_obj x₀)

/-- The basepoint of `eilenbergSubcomplex X x₀ k` as a `0`-simplex. -/
def eilenbergBasepoint (k : ℕ) : (eilenbergSubcomplex X x₀ k : SSet.{u}) _⦋0⦌ :=
  ⟨x₀, mem_eilenbergSubcomplex_basepoint x₀ k⟩

/-- Any two simplices of `Subcomplex.ofSimplex x₀` of the same dimension are equal. -/
theorem eq_of_mem_ofSimplex {m : SimplexCategoryᵒᵖ} {σ τ : X.obj m}
    (hσ : σ ∈ (SSet.Subcomplex.ofSimplex x₀).obj m)
    (hτ : τ ∈ (SSet.Subcomplex.ofSimplex x₀).obj m) : σ = τ := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hσ hτ
  obtain ⟨f, rfl⟩ := hσ
  obtain ⟨g, rfl⟩ := hτ
  have hfg : f = g := by
    apply SimplexCategory.Hom.ext
    ext i
    simp [Fin.eq_zero]
  rw [hfg]

/-- In dimensions strictly less than `k`, every simplex of `eilenbergSubcomplex X x₀ k` lies in
`Subcomplex.ofSimplex x₀`. -/
theorem mem_ofSimplex_of_mem_eilenbergSubcomplex {k m : ℕ} (hm : m < k)
    {σ : X _⦋m⦌} (hσ : σ ∈ (eilenbergSubcomplex X x₀ k).obj (op ⦋m⦌)) :
    σ ∈ (SSet.Subcomplex.ofSimplex x₀).obj (op ⦋m⦌) := by
  simpa using hσ m hm (𝟙 ⦋m⦌)

/-- In dimensions strictly less than `k`, `eilenbergSubcomplex X x₀ k` has at most one simplex. -/
theorem subsingleton_eilenbergSubcomplex_of_lt (k m : ℕ) (hm : m < k) :
    Subsingleton ((eilenbergSubcomplex X x₀ k : SSet.{u}) _⦋m⦌) :=
  ⟨fun a b ↦ Subtype.ext (eq_of_mem_ofSimplex x₀
    (mem_ofSimplex_of_mem_eilenbergSubcomplex x₀ hm a.2)
    (mem_ofSimplex_of_mem_eilenbergSubcomplex x₀ hm b.2))⟩

/-- A morphism `Δ[m] ⟶ X` factors through `eilenbergSubcomplex X x₀ k` iff its simplex belongs to
`eilenbergSubcomplex X x₀ k`. -/
private lemma range_le_eilenbergSubcomplex_iff {k m : ℕ} (f : Δ[m] ⟶ X) :
    SSet.Subcomplex.range f ≤ eilenbergSubcomplex X x₀ k ↔
      SSet.yonedaEquiv f ∈ (eilenbergSubcomplex X x₀ k).obj (op ⦋m⦌) := by
  rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]

/-- Every morphism from a simplicial set of dimension `< k` into `eilenbergSubcomplex X x₀ k`
is constant at the basepoint. -/
private lemma eq_const_of_hasDimensionLT {k : ℕ} {Y : SSet.{u}} [Y.HasDimensionLT k]
    (f : Y ⟶ (eilenbergSubcomplex X x₀ k : SSet.{u})) :
    f = SSet.const (eilenbergBasepoint x₀ k) := by
  ext ⟨n⟩ y
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨m, g, _, z, rfl⟩ := Y.exists_nonDegenerate y
  have hm : m < k := SSet.dim_lt_of_nonDegenerate (X := Y) z k
  let _ : Subsingleton ((eilenbergSubcomplex X x₀ k : SSet.{u}) _⦋m⦌) :=
    subsingleton_eilenbergSubcomplex_of_lt x₀ k m hm
  have h1 : f.app (op ⦋m⦌) z.1 = (SSet.const (eilenbergBasepoint x₀ k)).app (op ⦋m⦌) z.1 :=
    Subsingleton.elim _ _
  have h2 := congrArg ((eilenbergSubcomplex X x₀ k : SSet.{u}).map g.op) h1
  rw [← NatTrans.naturality_apply f g.op z.1,
    ← NatTrans.naturality_apply (SSet.const (eilenbergBasepoint x₀ k)) g.op z.1] at h2
  exact h2

/-- A morphism from `Y` of dimension `< k` to `X` whose range lies in `eilenbergSubcomplex X x₀ k`
equals `SSet.const x₀`. -/
private lemma eq_const_of_range_le_eilenbergSubcomplex {k : ℕ} {Y : SSet.{u}}
    [Y.HasDimensionLT k] (f : Y ⟶ X)
    (hf : SSet.Subcomplex.range f ≤ eilenbergSubcomplex X x₀ k) :
    f = SSet.const x₀ := by
  have hl : SSet.Subcomplex.lift f hf = SSet.const (eilenbergBasepoint x₀ k) :=
    eq_const_of_hasDimensionLT x₀ (SSet.Subcomplex.lift f hf)
  calc
    f = SSet.Subcomplex.lift f hf ≫ (eilenbergSubcomplex X x₀ k).ι := by simp
    _ = SSet.const (eilenbergBasepoint x₀ k) ≫ (eilenbergSubcomplex X x₀ k).ι := by rw [hl]
    _ = SSet.const x₀ := by ext ⟨n⟩ y; rfl

/-- The range of `SSet.const x₀` lies in `eilenbergSubcomplex X x₀ k`. -/
private lemma range_const_le_eilenbergSubcomplex {Y : SSet.{u}} (k : ℕ) :
    SSet.Subcomplex.range (SSet.const (X := Y) x₀) ≤ eilenbergSubcomplex X x₀ k := by
  rintro n _ ⟨y, rfl⟩
  have hmem : (SSet.const (X := Y) x₀).app n y ∈ (SSet.Subcomplex.ofSimplex x₀).obj n := by
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨SimplexCategory.const n.unop ⦋0⦌ 0, rfl⟩
  exact ofSimplex_le_eilenbergSubcomplex x₀ k n hmem

/-- If `X` is a Kan complex, then `eilenbergSubcomplex X x₀ k` is a Kan complex. -/
instance kanComplex_eilenbergSubcomplex [SSet.KanComplex X] (k : ℕ) :
    SSet.KanComplex (eilenbergSubcomplex X x₀ k : SSet.{u}) := by
  rw [SSet.KanComplex.iff]
  intro m i f hf
  by_cases hmk : m + 1 ≤ k
  · refine ⟨SSet.const (eilenbergBasepoint x₀ k), fun j hj ↦ ?_⟩
    let _ : SSet.HasDimensionLT (Δ[m] : SSet.{u}) k :=
      SSet.hasDimensionLT_of_le (Δ[m] : SSet.{u}) (m + 1) k hmk
    have hfj : f j hj = SSet.const (eilenbergBasepoint x₀ k) :=
      eq_const_of_hasDimensionLT x₀ (f j hj)
    rw [hfj, SSet.comp_const]
  · push Not at hmk
    let E := eilenbergSubcomplex X x₀ k
    let f' : ∀ (j : Fin (m + 2)) (_ : j ≠ i), Δ[m] ⟶ X := fun j hj ↦ f j hj ≫ E.ι
    have hf' : SSet.horn.IsCompatible f' := by
      cases m with
      | zero => trivial
      | succ m =>
        intro j₁ j₂ hj₁ hj₂ hlt
        simpa [f', Category.assoc] using hf.δ_pred_comp j₁ j₂ hj₁ hj₂ hlt =≫ E.ι
    obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
    have hrange : SSet.Subcomplex.range φ ≤ E := by
      rw [range_le_eilenbergSubcomplex_iff]
      intro j hj u
      have hcard : (Finset.univ.image u.toOrderHom).card ≤ j + 1 :=
        (Finset.card_image_le).trans (by simp)
      have hlt2 : (Finset.univ.image u.toOrderHom ∪ {i}).card < Fintype.card (Fin (m + 2)) := by
        have h1 : (Finset.univ.image u.toOrderHom ∪ {i}).card ≤
            (Finset.univ.image u.toOrderHom).card + 1 :=
          (Finset.card_union_le _ _).trans (by simp)
        simp only [Fintype.card_fin]
        omega
      obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_or] at hr
      obtain ⟨hr_img, hri⟩ := hr
      have hfac : ∃ (v : ⦋j⦌ ⟶ ⦋m⦌), v ≫ SimplexCategory.δ r = u := by
        have hne_r : ∀ a : Fin (j + 1), u.toOrderHom a ≠ r := fun a h ↦ hr_img ⟨a, h⟩
        let ffun : Fin (j + 1) → Fin (m + 1) :=
          fun a ↦ (Fin.exists_succAbove_eq (hne_r a)).choose
        have hffun : ∀ a, r.succAbove (ffun a) = u.toOrderHom a :=
          fun a ↦ (Fin.exists_succAbove_eq (hne_r a)).choose_spec
        let v : ⦋j⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
          ⟨ffun, fun a b hab ↦ (Fin.strictMono_succAbove r).le_iff_le.1 (by
            rw [hffun a, hffun b]; exact u.toOrderHom.monotone hab)⟩
        refine ⟨v, ?_⟩
        apply SimplexCategory.Hom.ext
        ext a
        exact congrArg Fin.val (hffun a)
      obtain ⟨v, rfl⟩ := hfac
      have hstep : X.map (v ≫ SimplexCategory.δ r).op (SSet.yonedaEquiv φ) =
          X.map v.op (SSet.yonedaEquiv (SSet.stdSimplex.δ r ≫ φ)) := by
        rw [op_comp, Functor.map_comp, types_comp_apply]
        congr 1
        exact (SSet.stdSimplex.yonedaEquiv_δ_comp φ r).symm
      rw [hstep, hφ r hri]
      have hmemE : X.map v.op (SSet.yonedaEquiv (f' r hri)) ∈ E.obj (op ⦋j⦌) := by
        have hv : SSet.yonedaEquiv (f' r hri) ∈ E.obj (op ⦋m⦌) := by
          change (E.ι.app _ (SSet.yonedaEquiv (f r hri))) ∈ E.obj (op ⦋m⦌)
          exact (SSet.yonedaEquiv (f r hri)).2
        exact E.map v.op hv
      exact mem_ofSimplex_of_mem_eilenbergSubcomplex x₀ hj hmemE
    refine ⟨SSet.Subcomplex.lift φ hrange, fun j hj ↦ ?_⟩
    rw [← cancel_mono E.ι, Category.assoc, SSet.Subcomplex.lift_ι]
    exact hφ j hj

end EilenbergSubcomplex

section DeformationRetraction

variable {X : SSet.{u}} [SSet.KanComplex X] (x₀ : X _⦋0⦌)

private lemma ι₀_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ f ▷ Δ[1] = f ≫ SSet.ι₀ := by
  ext : 1 <;> simp [SSet.ι₀]

private lemma ι₁_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ f ▷ Δ[1] = f ≫ SSet.ι₁ := by
  ext : 1 <;> simp [SSet.ι₁]

/-- Given `g : (∂Δ[d] : SSet) ⊗ Δ[1] ⟶ X` and `f : Δ[d] ⟶ X` agreeing at `t = 1`, there exists
an extension `h : Δ[d] ⊗ Δ[1] ⟶ X` agreeing with `g` on `∂Δ[d] ⊗ Δ[1]` and with `f` at `t = 1`. -/
private lemma exists_cylinder_extension {d : ℕ} (g : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (f : Δ[d] ⟶ X) (hcomm : SSet.ι₁ ≫ g = ∂Δ[d].ι ≫ f) :
    ∃ h : Δ[d] ⊗ Δ[1] ⟶ X,
      ∂Δ[d].ι ▷ Δ[1] ≫ h = g ∧ SSet.ι₁ ≫ h = f := by
  let p : (ihom (Δ[d] : SSet.{u})).obj X ⟶ (ihom (∂Δ[d] : SSet.{u})).obj X :=
    (MonoidalClosed.pre ∂Δ[d].ι).app X
  let bot : Δ[1] ⟶ (ihom (∂Δ[d] : SSet.{u})).obj X := curry g
  let topMap : Δ[0] ⟶ (ihom (Δ[d] : SSet.{u})).obj X := curry (fst Δ[d] Δ[0] ≫ f)
  let fam : ∀ (j : Fin 2) (_ : j ≠ (1 : Fin 2)), Δ[0] ⟶ (ihom (Δ[d] : SSet.{u})).obj X :=
    fun _ _ ↦ topMap
  have hfam : SSet.horn.IsCompatible fam := trivial
  have hsq : ∀ (j : Fin 2) (hj : j ≠ (1 : Fin 2)),
      fam j hj ≫ p = SSet.stdSimplex.δ j ≫ bot := by
    intro j hj
    have hj0 : j = 0 := by fin_cases j <;> [rfl; exact (hj rfl).elim]
    subst hj0
    apply uncurry_injective
    dsimp only [fam, topMap, bot, p]
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
      SSet.whiskerLeft_stdSimplex_δ_zero, Category.assoc, hcomm, ← whiskerRight_fst_assoc]
  obtain ⟨φ, hφ_face, hφ_bot⟩ := hfam.exists_lift p bot hsq
  refine ⟨uncurry φ, ?_, ?_⟩
  · have h1 : uncurry (φ ≫ p) = uncurry bot := congrArg uncurry hφ_bot
    simpa [p, bot, uncurry_pre_app, uncurry_curry] using h1
  · have h0 := congrArg uncurry (hφ_face 0 (by decide))
    rw [uncurry_natural_left, uncurry_curry, SSet.whiskerLeft_stdSimplex_δ_zero,
      Category.assoc] at h0
    exact (cancel_epi (fst (Δ[d] : SSet.{u}) Δ[0])).1 h0

/-- Concatenation of a relative homotopy `K : PtSimplex.Homotopy .const p` with a cylinder
`h' : Δ[d] ⊗ Δ[1] ⟶ X` whose `t = 0` face is `p.map` and whose boundary `∂Δ[d] ⊗ Δ[1]` equals `g`,
producing `h : Δ[d] ⊗ Δ[1] ⟶ X` with the same boundary `g`, same `t = 1` face, and constant
`t = 0` face `const x₀`. -/
private lemma exists_concat_cylinder {d : ℕ}
    (g : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h' : Δ[d] ⊗ Δ[1] ⟶ X)
    (p : X.PtSimplex d x₀)
    (h'bd : ∂Δ[d].ι ▷ Δ[1] ≫ h' = g)
    (h'₀ : SSet.ι₀ ≫ h' = p.map)
    (hg₀ : SSet.ι₀ ≫ g = SSet.const x₀)
    (K : SSet.PtSimplex.Homotopy SSet.RelativeMorphism.const p) :
    ∃ h : Δ[d] ⊗ Δ[1] ⟶ X,
      ∂Δ[d].ι ▷ Δ[1] ≫ h = g ∧ SSet.ι₁ ≫ h = SSet.ι₁ ≫ h' ∧ SSet.ι₀ ≫ h = SSet.const x₀ := by
  let pFib : (ihom (Δ[d] : SSet.{u})).obj X ⟶ (ihom (∂Δ[d] : SSet.{u})).obj X :=
    (MonoidalClosed.pre ∂Δ[d].ι).app X
  let bot : Δ[2] ⟶ (ihom (∂Δ[d] : SSet.{u})).obj X := SSet.stdSimplex.σ 0 ≫ curry g
  let fam : ∀ (j : Fin 3) (_ : j ≠ (1 : Fin 3)), Δ[1] ⟶ (ihom (Δ[d] : SSet.{u})).obj X :=
    fun j _ ↦ if j = 0 then curry h' else curry K.h
  have hfam0 : fam 0 (by decide) = curry h' := rfl
  have hfam2 : fam 2 (by decide) = curry K.h := rfl
  have hfam : SSet.horn.IsCompatible fam := by
    intro j₁ j₂ hj₁ hj₂ hlt
    fin_cases j₁ <;> fin_cases j₂
    · simp at hlt
    · exact (hj₂ rfl).elim
    · apply uncurry_injective
      change uncurry (SSet.stdSimplex.δ (1 : Fin 2) ≫ fam 0 (by decide)) =
        uncurry (SSet.stdSimplex.δ (0 : Fin 2) ≫ fam 2 (by decide))
      rw [hfam0, hfam2, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        SSet.whiskerLeft_stdSimplex_δ_one, SSet.whiskerLeft_stdSimplex_δ_zero,
        Category.assoc, Category.assoc, h'₀, K.h₁]
    · exact (hj₁ rfl).elim
    · exact (hj₁ rfl).elim
    · exact (hj₁ rfl).elim
    · simp at hlt
    · exact (hj₂ rfl).elim
    · simp at hlt
  have hsq : ∀ (j : Fin 3) (hj : j ≠ (1 : Fin 3)),
      fam j hj ≫ pFib = SSet.stdSimplex.δ j ≫ bot := by
    intro j hj
    fin_cases j
    · apply uncurry_injective
      change uncurry (fam 0 (by decide) ≫ pFib) =
        uncurry (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ curry g)
      have hδσ : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
          𝟙 (Δ[1] : SSet.{u}) :=
        CosimplicialObject.δ_comp_σ_self SSet.stdSimplex (i := (0 : Fin 2))
      rw [hfam0, uncurry_pre_app, uncurry_curry, ← Category.assoc, hδσ, Category.id_comp,
        uncurry_curry, h'bd]
    · exact (hj rfl).elim
    · apply uncurry_injective
      change uncurry (fam 2 (by decide) ≫ pFib) =
        uncurry (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ curry g)
      rw [hfam2, uncurry_pre_app, uncurry_curry, K.rel]
      have hconst_lhs : fst (∂Δ[d] : SSet.{u}) Δ[1] ≫
          SSet.const (⟨x₀, SSet.Subcomplex.mem_ofSimplex_obj x₀⟩ :
            (SSet.Subcomplex.ofSimplex x₀ : SSet.{u}) _⦋0⦌) ≫
          (SSet.Subcomplex.ofSimplex x₀).ι = SSet.const x₀ := by
        ext ⟨n⟩ y; rfl
      rw [hconst_lhs]
      have hδσ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective
        refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases t <;> rfl
      rw [← Category.assoc, hδσ]
      have hfac : (∂Δ[d] : SSet.{u}) ◁ SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          fst (∂Δ[d] : SSet.{u}) Δ[1] ≫ SSet.ι₀ := by
        ext : 1
        · simp
        · simp only [SSet.ι₀, Category.assoc, lift_snd]
          ext ⟨n⟩ y; rfl
      rw [uncurry_natural_left, uncurry_curry, hfac, Category.assoc, hg₀, SSet.comp_const]
  obtain ⟨φ, hφ_face, hφ_bot⟩ := hfam.exists_lift pFib bot hsq
  let h : Δ[d] ⊗ Δ[1] ⟶ X := uncurry (SSet.stdSimplex.δ (1 : Fin 3) ≫ φ)
  refine ⟨h, ?_, ?_, ?_⟩
  · have hδσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_succ SSet.stdSimplex (i := (0 : Fin 2))
    have h1 : uncurry ((SSet.stdSimplex.δ (1 : Fin 3) ≫ φ) ≫ pFib) = g := by
      rw [Category.assoc, hφ_bot]
      dsimp only [bot]
      rw [← Category.assoc, hδσ, Category.id_comp, uncurry_curry]
    rw [uncurry_pre_app] at h1
    exact h1
  · have hδ : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
    have hface : SSet.stdSimplex.δ (0 : Fin 2) ≫ (SSet.stdSimplex.δ (1 : Fin 3) ≫ φ) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ curry h' := by
      rw [← Category.assoc, hδ, Category.assoc, hφ_face 0 (by decide), hfam0]
    have hstep := congrArg uncurry hface
    rw [uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2))
        (g := SSet.stdSimplex.δ (1 : Fin 3) ≫ φ),
      uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2)) (g := curry h'),
      uncurry_curry, SSet.whiskerLeft_stdSimplex_δ_zero, Category.assoc, Category.assoc] at hstep
    exact (cancel_epi (fst (Δ[d] : SSet.{u}) Δ[0])).1 hstep
  · have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl).symm
    have hface : SSet.stdSimplex.δ (1 : Fin 2) ≫ (SSet.stdSimplex.δ (1 : Fin 3) ≫ φ) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ curry K.h := by
      rw [← Category.assoc, hδ, Category.assoc, hφ_face 2 (by decide), hfam2]
    have hstep := congrArg uncurry hface
    rw [uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2))
        (g := SSet.stdSimplex.δ (1 : Fin 3) ≫ φ),
      uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2)) (g := curry K.h),
      uncurry_curry, SSet.whiskerLeft_stdSimplex_δ_one, Category.assoc, Category.assoc,
      K.h₀] at hstep
    exact (cancel_epi (fst (Δ[d] : SSet.{u}) Δ[0])).1 hstep

/-- Data carried at step `d` of the inductive construction of the deformation retraction
`X ⊗ Δ[1] ⟶ X` onto `E := eilenbergSubcomplex X x₀ k`. -/
private structure StageData (k d : ℕ) where
  F : (SSet.skeletonOfMono (eilenbergSubcomplex X x₀ k).ι d : SSet.{u}) ⟶ (ihom Δ[1]).obj X
  h₁ : SSet.ι₁ ≫ (β_ _ Δ[1]).hom ≫ uncurry F =
    (SSet.skeletonOfMono (eilenbergSubcomplex X x₀ k).ι d).ι
  h₀ : SSet.Subcomplex.range (SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ uncurry F) ≤
    eilenbergSubcomplex X x₀ k

omit [SSet.KanComplex X] in
private lemma braiding_uncurry_natural_left {A B : SSet.{u}} (f : A ⟶ B)
    (G : B ⟶ (ihom Δ[1]).obj X) :
    f ▷ Δ[1] ≫ (β_ B Δ[1]).hom ≫ uncurry G = (β_ A Δ[1]).hom ≫ uncurry (f ≫ G) := by
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
    ← uncurry_natural_left]

omit [SSet.KanComplex X] in
private lemma ι₀_braiding_uncurry_natural_left {A B : SSet.{u}} (f : A ⟶ B)
    (G : B ⟶ (ihom Δ[1]).obj X) :
    f ≫ SSet.ι₀ ≫ (β_ B Δ[1]).hom ≫ uncurry G =
      SSet.ι₀ ≫ (β_ A Δ[1]).hom ≫ uncurry (f ≫ G) := by
  rw [← braiding_uncurry_natural_left, ← Category.assoc, ← ι₀_whiskerRight, Category.assoc]

omit [SSet.KanComplex X] in
private lemma ι₁_braiding_uncurry_natural_left {A B : SSet.{u}} (f : A ⟶ B)
    (G : B ⟶ (ihom Δ[1]).obj X) :
    f ≫ SSet.ι₁ ≫ (β_ B Δ[1]).hom ≫ uncurry G =
      SSet.ι₁ ≫ (β_ A Δ[1]).hom ≫ uncurry (f ≫ G) := by
  rw [← braiding_uncurry_natural_left, ← Category.assoc, ← ι₁_whiskerRight, Category.assoc]

/-- Base stage `d = 0`: stationary homotopy on `skeletonOfMono E.ι 0 = Subcomplex.range E.ι`. -/
private noncomputable def stageZero (k : ℕ) : StageData x₀ k 0 := by
  let E := eilenbergSubcomplex X x₀ k
  let S0 := SSet.skeletonOfMono E.ι 0
  let H0 : (S0 : SSet.{u}) ⊗ Δ[1] ⟶ X := fst (S0 : SSet.{u}) Δ[1] ≫ S0.ι
  let F0 : (S0 : SSet.{u}) ⟶ (ihom Δ[1]).obj X := curry ((β_ Δ[1] (S0 : SSet.{u})).hom ≫ H0)
  have hH0 : (β_ (S0 : SSet.{u}) Δ[1]).hom ≫ uncurry F0 = H0 := by
    simp [F0]
  refine ⟨F0, ?_, ?_⟩
  · rw [hH0]
    dsimp only [H0]
    rw [SSet.ι₁, lift_fst_assoc, Category.id_comp]
  · rw [hH0]
    have hι : SSet.ι₀ ≫ H0 = S0.ι := by
      dsimp only [H0]
      rw [SSet.ι₀, lift_fst_assoc, Category.id_comp]
    rw [hι]
    rintro n _ ⟨⟨y, hy⟩, rfl⟩
    rw [SSet.skeletonOfMono_zero E.ι] at hy
    obtain ⟨z, rfl⟩ := hy
    exact z.2

/-- Inductive step `d → d + 1` extending `StageData x₀ k d` across `relativeCellComplexOfMono`. -/
private noncomputable def stageSucc (k : ℕ)
    (h₀_conn : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = v)
    (hπ : ∀ j : ℕ, 1 ≤ j → j < k → Subsingleton (SSet.KanComplex.π j X x₀))
    {d : ℕ} (sd : StageData x₀ k d) :
    { sd' : StageData x₀ k (d + 1) //
      SSet.relativeCellComplexOfMono.r (eilenbergSubcomplex X x₀ k).ι d ≫ sd'.F = sd.F } := by
  let E := eilenbergSubcomplex X x₀ k
  have hcell : ∀ c : SSet.relativeCellComplexOfMono.Cell E.ι d,
      ∃ h : Δ[d] ⊗ Δ[1] ⟶ X,
        ∂Δ[d].ι ▷ Δ[1] ≫ h =
          (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t E.ι d) ▷ Δ[1] ≫
            (β_ _ Δ[1]).hom ≫ uncurry sd.F ∧
        SSet.ι₁ ≫ h = c.map ∧
        SSet.Subcomplex.range (SSet.ι₀ ≫ h) ≤ E := by
    intro c
    let g : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
      (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t E.ι d) ▷ Δ[1] ≫
        (β_ _ Δ[1]).hom ≫ uncurry sd.F
    have hg₁ : SSet.ι₁ ≫ g = ∂Δ[d].ι ≫ c.map := by
      dsimp only [g]
      rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, sd.h₁,
        Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
    have hg₀_range : SSet.Subcomplex.range (SSet.ι₀ ≫ g) ≤ E := by
      dsimp only [g]
      rw [← Category.assoc, ι₀_whiskerRight, Category.assoc]
      intro n x hx
      obtain ⟨y, rfl⟩ := hx
      exact sd.h₀ n ⟨(c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t E.ι d).app n y, rfl⟩
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨e, he1, he0⟩ := h₀_conn c.simplex
      let h : Δ[0] ⊗ Δ[1] ⟶ X := snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e
      refine ⟨h, ?_, ?_, ?_⟩
      · ext ⟨n⟩ ⟨a, b⟩
        exact False.elim (by simpa [SSet.boundary_zero] using a.2)
      · apply SSet.yonedaEquiv.injective
        have h1 : SSet.ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = SSet.stdSimplex.δ (0 : Fin 2) := by
          simp [SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const]
        rw [← Category.assoc, h1, SSet.stdSimplex.yonedaEquiv_δ_comp]
        simpa [SSet.relativeCellComplexOfMono.Cell.map, SSet.yonedaEquiv_const] using he0
      · have h0 : SSet.ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = SSet.stdSimplex.δ (1 : Fin 2) := by
          simp [SSet.ι₀, SSet.stdSimplex.δ_one_eq_const]
        have hι0 : SSet.ι₀ ≫ h = SSet.const x₀ := by
          apply SSet.yonedaEquiv.injective
          rw [← Category.assoc, h0, SSet.stdSimplex.yonedaEquiv_δ_comp]
          simpa [SSet.yonedaEquiv_const] using he1
        rw [hι0]
        exact range_const_le_eilenbergSubcomplex x₀ k
    · obtain ⟨h', hh'bd, hh'₁⟩ := exists_cylinder_extension g c.map hg₁
      by_cases hdk : d < k
      · let _ : SSet.HasDimensionLT (∂Δ[d] : SSet.{u}) k :=
          SSet.hasDimensionLT_of_le (∂Δ[d] : SSet.{u}) d k (Nat.le_of_lt hdk)
        have hg₀_const : SSet.ι₀ ≫ g = SSet.const x₀ :=
          eq_const_of_range_le_eilenbergSubcomplex x₀ (SSet.ι₀ ≫ g) hg₀_range
        let p : X.PtSimplex d x₀ :=
          { map := SSet.ι₀ ≫ h'
            comm := by
              rw [← Category.assoc, ← ι₀_whiskerRight, Category.assoc, hh'bd, hg₀_const]
              ext ⟨n⟩ y; rfl }
        have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        let _ : Subsingleton (SSet.KanComplex.π (m + 1) X x₀) := hπ (m + 1) hd_pos hdk
        have hpeq : SSet.KanComplex.π.mk (SSet.RelativeMorphism.const (y := x₀)) =
            SSet.KanComplex.π.mk p := Subsingleton.elim _ _
        obtain ⟨K⟩ := SSet.KanComplex.π.mk_eq_mk_iff_nonempty_homotopy.1 hpeq
        obtain ⟨h, hhbd, hh₁, hh₀⟩ :=
          exists_concat_cylinder x₀ g h' p hh'bd rfl hg₀_const K
        refine ⟨h, hhbd, hh₁.trans hh'₁, ?_⟩
        rw [hh₀]
        exact range_const_le_eilenbergSubcomplex x₀ k
      · push Not at hdk
        refine ⟨h', hh'bd, hh'₁, ?_⟩
        rw [range_le_eilenbergSubcomplex_iff]
        intro j hj u
        have hjd : j < d := lt_of_lt_of_le hj hdk
        have hmem_bd :
            SSet.stdSimplex.objEquiv.{u}.symm u ∈ (∂Δ[d] : SSet.Subcomplex _).obj _ := by
          change ¬ Function.Surjective
            (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm u)).toOrderHom
          rw [Equiv.apply_symm_apply]
          intro hsurj
          have hle : d + 1 ≤ j + 1 := by
            simpa using Fintype.card_le_of_surjective _ hsurj
          omega
        have hval : X.map u.op (SSet.yonedaEquiv (SSet.ι₀ ≫ h')) =
            (∂Δ[d].ι ≫ SSet.ι₀ ≫ h').app (op ⦋j⦌)
              ⟨SSet.stdSimplex.objEquiv.{u}.symm u, hmem_bd⟩ := by
          rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
          rfl
        rw [hval, ← Category.assoc, ← ι₀_whiskerRight, Category.assoc, hh'bd]
        have hmemE : (SSet.ι₀ ≫ g).app (op ⦋j⦌)
            ⟨SSet.stdSimplex.objEquiv.{u}.symm u, hmem_bd⟩ ∈ E.obj (op ⦋j⦌) :=
          hg₀_range (op ⦋j⦌) ⟨⟨SSet.stdSimplex.objEquiv.{u}.symm u, hmem_bd⟩, rfl⟩
        exact mem_ofSimplex_of_mem_eilenbergSubcomplex x₀ hj hmemE
  let cellH : SSet.relativeCellComplexOfMono.Cell E.ι d → (Δ[d] ⊗ Δ[1] ⟶ X) :=
    fun c ↦ (hcell c).choose
  have hcell_bd : ∀ c, ∂Δ[d].ι ▷ Δ[1] ≫ cellH c =
      (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t E.ι d) ▷ Δ[1] ≫
        (β_ _ Δ[1]).hom ≫ uncurry sd.F := fun c ↦ (hcell c).choose_spec.1
  have hcell_1 : ∀ c, SSet.ι₁ ≫ cellH c = c.map := fun c ↦ (hcell c).choose_spec.2.1
  have hcell_0 : ∀ c, SSet.Subcomplex.range (SSet.ι₀ ≫ cellH c) ≤ E :=
    fun c ↦ (hcell c).choose_spec.2.2
  let cellF : SSet.relativeCellComplexOfMono.Cell E.ι d → (Δ[d] ⟶ (ihom Δ[1]).obj X) :=
    fun c ↦ curry ((β_ Δ[1] Δ[d]).hom ≫ cellH c)
  have hcellF_unc : ∀ c, (β_ Δ[d] Δ[1]).hom ≫ uncurry (cellF c) = cellH c := fun c ↦ by
    simp [cellF]
  let sigmaF : SSet.relativeCellComplexOfMono.sigmaStdSimplex E.ι d ⟶ (ihom Δ[1]).obj X :=
    Sigma.desc cellF
  have hcomm : SSet.relativeCellComplexOfMono.t E.ι d ≫ sd.F =
      SSet.relativeCellComplexOfMono.l E.ι d ≫ sigmaF := by
    ext c : 1
    change c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t E.ι d ≫ sd.F =
      c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.l E.ι d ≫ sigmaF
    rw [SSet.relativeCellComplexOfMono.Cell.ι_l_assoc]
    simp only [sigmaF, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]
    apply uncurry_injective
    apply (cancel_epi (β_ (∂Δ[d] : SSet.{u}) Δ[1]).hom).1
    rw [← Category.assoc, ← braiding_uncurry_natural_left, ← braiding_uncurry_natural_left,
      hcellF_unc]
    exact (hcell_bd c).symm
  let F' : (SSet.skeletonOfMono E.ι (d + 1) : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
    (SSet.relativeCellComplexOfMono.isPushout E.ι d).desc sd.F sigmaF hcomm
  have hrF : SSet.relativeCellComplexOfMono.r E.ι d ≫ F' = sd.F :=
    (SSet.relativeCellComplexOfMono.isPushout E.ι d).inl_desc sd.F sigmaF hcomm
  have hbF : SSet.relativeCellComplexOfMono.b E.ι d ≫ F' = sigmaF :=
    (SSet.relativeCellComplexOfMono.isPushout E.ι d).inr_desc sd.F sigmaF hcomm
  have h₁' : SSet.ι₁ ≫ (β_ _ Δ[1]).hom ≫ uncurry F' = (SSet.skeletonOfMono E.ι (d + 1)).ι := by
    apply (SSet.relativeCellComplexOfMono.isPushout E.ι d).hom_ext
    · rw [ι₁_braiding_uncurry_natural_left, hrF, sd.h₁, SSet.Subcomplex.homOfLE_ι]
    · ext c : 1
      change c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b E.ι d ≫
          SSet.ι₁ ≫ (β_ _ Δ[1]).hom ≫ uncurry F' =
        c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b E.ι d ≫
          (SSet.skeletonOfMono E.ι (d + 1)).ι
      rw [← Category.assoc, ι₁_braiding_uncurry_natural_left, Category.assoc, hbF]
      simp only [sigmaF, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]
      rw [hcellF_unc, hcell_1 c, c.ι_b_ι]
  have h₀' : SSet.Subcomplex.range (SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ uncurry F') ≤ E := by
    intro n x hx
    obtain ⟨y, rfl⟩ := hx
    have hunion := SSet.relativeCellComplexOfMono.range_r_app_union_range_b_app E.ι d n
    have hy : y ∈ Set.range ((SSet.relativeCellComplexOfMono.r E.ι d).app n) ∪
        Set.range ((SSet.relativeCellComplexOfMono.b E.ι d).app n) := by
      rw [hunion]; trivial
    rcases hy with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
    · have h1 := congrFun (congrArg (fun f ↦ f.app n)
        (ι₀_braiding_uncurry_natural_left (SSet.relativeCellComplexOfMono.r E.ι d) F')) y₁
      rw [hrF] at h1
      change (SSet.relativeCellComplexOfMono.r E.ι d ≫
        SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ uncurry F').app n y₁ ∈ E.obj n
      rw [h1]
      exact sd.h₀ n ⟨y₁, rfl⟩
    · cases n with | op n =>
      induction n using SimplexCategory.rec with | _ m
      obtain ⟨c, s, rfl⟩ := SSet.relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective y₂
      have h2 := congrFun (congrArg (fun f ↦ f.app (op ⦋m⦌))
        (ι₀_braiding_uncurry_natural_left
          (c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b E.ι d) F')) s
      have hcomp :
          (c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b E.ι d) ≫ F' = cellF c := by
        rw [Category.assoc, hbF]; simp [sigmaF]
      rw [hcomp, hcellF_unc] at h2
      change ((c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b E.ι d) ≫
        SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ uncurry F').app (op ⦋m⦌) s ∈ E.obj (op ⦋m⦌)
      rw [h2]
      exact hcell_0 c (op ⦋m⦌) ⟨s, rfl⟩
  exact ⟨⟨F', h₁', h₀'⟩, hrF⟩

/-- Strong simplicial deformation retraction of a `(k - 1)`-connected Kan complex onto its
`k`-th Eilenberg subcomplex. -/
theorem exists_retraction_eilenbergSubcomplex (k : ℕ)
    (h₀_conn : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = v)
    (hπ : ∀ j : ℕ, 1 ≤ j → j < k → Subsingleton (SSet.KanComplex.π j X x₀)) :
    ∃ r : X ⟶ (eilenbergSubcomplex X x₀ k : SSet.{u}),
      (eilenbergSubcomplex X x₀ k).ι ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (r ≫ (eilenbergSubcomplex X x₀ k).ι) (𝟙 X)) := by
  let E := eilenbergSubcomplex X x₀ k
  let stages : ∀ d : ℕ, StageData x₀ k d := Nat.rec (stageZero x₀ k)
    (fun _ sd ↦ (stageSucc x₀ k h₀_conn hπ sd).1)
  have hstep : ∀ d : ℕ,
      SSet.relativeCellComplexOfMono.r E.ι d ≫ (stages (d + 1)).F = (stages d).F :=
    fun d ↦ (stageSucc x₀ k h₀_conn hπ (stages d)).2
  have hle : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono E.ι).monotone h) ≫ (stages d₂).F =
        (stages d₁).F := by
    intro d₁ d₂ h
    induction h with
    | refl =>
      rw [SSet.Subcomplex.homOfLE_refl, Category.id_comp]
    | @step m hm ih =>
      have hcomp :
          SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono E.ι).monotone (Nat.le_succ_of_le hm)) =
          SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono E.ι).monotone hm) ≫
            SSet.relativeCellComplexOfMono.r E.ι m := rfl
      rw [hcomp, Category.assoc, hstep m, ih]
  have hmem_sk : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
      x ∈ (SSet.skeletonOfMono E.ι (n.unop.len + 1)).obj n := by
    intro n x
    cases n with | op m =>
    induction m using SimplexCategory.rec with | _ m
    rw [SSet.skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self m)]
    trivial
  let F : X ⟶ (ihom Δ[1]).obj X :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        (stages (n.unop.len + 1)).F.app n ⟨x, hmem_sk n x⟩
      naturality := fun {n₁ n₂} u ↦ by
        ext x
        change (stages (n₂.unop.len + 1)).F.app n₂ ⟨X.map u x, hmem_sk n₂ (X.map u x)⟩ =
          ((ihom Δ[1]).obj X).map u ((stages (n₁.unop.len + 1)).F.app n₁ ⟨x, hmem_sk n₁ x⟩)
        let d := max (n₁.unop.len + 1) (n₂.unop.len + 1)
        have h1 : n₁.unop.len + 1 ≤ d := le_max_left _ _
        have h2 : n₂.unop.len + 1 ≤ d := le_max_right _ _
        have hf1 := congrFun (congrArg (fun f ↦ f.app n₁) (hle h1)) ⟨x, hmem_sk n₁ x⟩
        have hf2 := congrFun (congrArg (fun f ↦ f.app n₂) (hle h2))
          ⟨X.map u x, hmem_sk n₂ (X.map u x)⟩
        rw [← hf1, ← hf2]
        exact NatTrans.naturality_apply (stages d).F u
          ((SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono E.ι).monotone h1)).app n₁
            ⟨x, hmem_sk n₁ x⟩) }
  have hF_restrict : ∀ d : ℕ, (SSet.skeletonOfMono E.ι d).ι ≫ F = (stages d).F := by
    intro d
    ext ⟨m⟩ ⟨x, hx⟩
    induction m using SimplexCategory.rec with | _ m
    let d' := max d (m + 1)
    have h1 : d ≤ d' := le_max_left _ _
    have h2 : m + 1 ≤ d' := le_max_right _ _
    have hf1 := congrFun (congrArg (fun f ↦ f.app (op ⦋m⦌)) (hle h1)) ⟨x, hx⟩
    have hf2 := congrFun (congrArg (fun f ↦ f.app (op ⦋m⦌)) (hle h2))
      ⟨x, hmem_sk (op ⦋m⦌) x⟩
    change (stages (m + 1)).F.app (op ⦋m⦌) ⟨x, hmem_sk (op ⦋m⦌) x⟩ =
      (stages d).F.app (op ⦋m⦌) ⟨x, hx⟩
    rw [← hf1, ← hf2]
    rfl
  let H : X ⊗ Δ[1] ⟶ X := (β_ X Δ[1]).hom ≫ uncurry F
  have hH₁ : SSet.ι₁ ≫ H = 𝟙 X := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m
    let sx : (SSet.skeletonOfMono E.ι (m + 1) : SSet.{u}) _⦋m⦌ := ⟨x, hmem_sk (op ⦋m⦌) x⟩
    have h := congrFun (congrArg (fun f ↦ f.app (op ⦋m⦌))
      (ι₁_braiding_uncurry_natural_left (SSet.skeletonOfMono E.ι (m + 1)).ι F)) sx
    rw [hF_restrict (m + 1), (stages (m + 1)).h₁] at h
    exact h
  have hH₀_range : SSet.Subcomplex.range (SSet.ι₀ ≫ H) ≤ E := by
    rintro ⟨m⟩ _ ⟨x, rfl⟩
    induction m using SimplexCategory.rec with | _ m
    let sx : (SSet.skeletonOfMono E.ι (m + 1) : SSet.{u}) _⦋m⦌ := ⟨x, hmem_sk (op ⦋m⦌) x⟩
    have h := congrFun (congrArg (fun f ↦ f.app (op ⦋m⦌))
      (ι₀_braiding_uncurry_natural_left (SSet.skeletonOfMono E.ι (m + 1)).ι F)) sx
    rw [hF_restrict (m + 1)] at h
    change (SSet.ι₀ ≫ H).app (op ⦋m⦌) x ∈ E.obj (op ⦋m⦌)
    have hx' : ((SSet.skeletonOfMono E.ι (m + 1)).ι ≫ SSet.ι₀ ≫ H).app (op ⦋m⦌) sx =
        (SSet.ι₀ ≫ H).app (op ⦋m⦌) x := rfl
    rw [← hx', h]
    exact (stages (m + 1)).h₀ (op ⦋m⦌) ⟨sx, rfl⟩
  let r : X ⟶ (E : SSet.{u}) := SSet.Subcomplex.lift (SSet.ι₀ ≫ H) hH₀_range
  have hrι : r ≫ E.ι = SSet.ι₀ ≫ H := SSet.Subcomplex.lift_ι _ _
  have hιr : E.ι ≫ r = 𝟙 (E : SSet.{u}) := by
    rw [← cancel_mono E.ι, Category.assoc, hrι, Category.id_comp]
    have hE0 : E.ι = SSet.Subcomplex.lift E.ι (by simp [SSet.skeletonOfMono_zero]) ≫
        (SSet.skeletonOfMono E.ι 0).ι := by simp
    rw [hE0, Category.assoc, ι₀_braiding_uncurry_natural_left, hF_restrict 0]
    have h0 : SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ uncurry (stages 0).F =
        (SSet.skeletonOfMono E.ι 0).ι := by
      dsimp only [stages, stageZero]
      simp [SSet.ι₀]
      rfl
    rw [h0, SSet.Subcomplex.lift_ι]
  exact ⟨r, hιr, ⟨SSet.Homotopy.mk' H hrι.symm hH₁⟩⟩

end DeformationRetraction

section BoundedCohomology

/-- For a `(k - 1)`-connected Kan complex `X : SSet.{0}`, the inclusion of its `k`-th Eilenberg
subcomplex induces an isomorphism on real bounded simplicial cohomology in every degree `n`. -/
theorem isIso_boundedCohomologyMap_eilenbergSubcomplex {X : SSet.{0}} [SSet.KanComplex X]
    (x₀ : X _⦋0⦌) (k n : ℕ)
    (h₀_conn : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = v)
    (hπ : ∀ j : ℕ, 1 ≤ j → j < k → Subsingleton (SSet.KanComplex.π j X x₀)) :
    IsIso (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ)
      (eilenbergSubcomplex X x₀ k).ι n) := by
  obtain ⟨r, hιr, ⟨H⟩⟩ := exists_retraction_eilenbergSubcomplex x₀ k h₀_conn hπ
  refine ⟨⟨PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) r n, ?_, ?_⟩⟩
  · rw [← PaperLib.SSet.boundedCohomologyMap_comp,
      PaperLib.CategoryTheory.SimplicialObject.Homotopy.congr_boundedCohomologyMap
        H.toSimplicialObjectHomotopy ℝ ℝ n,
      PaperLib.SSet.boundedCohomologyMap_id]
  · rw [← PaperLib.SSet.boundedCohomologyMap_comp, hιr, PaperLib.SSet.boundedCohomologyMap_id]

private lemma sum_neg_one_pow_fin (m : ℕ) :
    (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · have hm' : ¬ Even (m + 1) := by
        simpa [Nat.even_add_one] using hm
      have hpow : (-1 : ℤ) ^ (m + 1) = -1 := by
        rw [pow_succ, hm.neg_one_pow]; ring
      simp [hm, hm', hpow]
    · have hm' : Even (m + 1) := by
        simpa [Nat.even_add_one] using hm
      have hodd : Odd m := Nat.not_even_iff_odd.1 hm
      have hpow : (-1 : ℤ) ^ (m + 1) = 1 := by
        rw [pow_succ, hodd.neg_one_pow]; ring
      simp [hm, hm', hpow]

/-- If a simplicial set `X` has at most one simplex in every degree `m ≤ n` (for `n ≥ 1`), then
its real bounded simplicial cohomology in degree `n` vanishes. -/
theorem isZero_boundedCohomology_of_subsingleton_le (X : SSet.{0}) {n : ℕ} (hn : 1 ≤ n)
    (hsub : ∀ m ≤ n, Subsingleton (X _⦋m⦌)) :
    IsZero (PaperLib.SSet.boundedCohomology X ℝ ℝ n) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    rw [Limits.IsZero.iff_id_eq_zero]
    ext α
    simp only [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply]
    obtain ⟨z, rfl⟩ :=
      (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).moduleCat_homologyπ_surjective (m + 1) α
    let φ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X (m + 1) :=
      (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (m + 1) z
    let φ_u : (PaperLib.SSet.cochainComplex X ℝ ℝ).X (m + 1) :=
      (PaperLib.SSet.boundedCochainInclusion X ℝ ℝ).f (m + 1) φ
    have hφ_u : φ_u = φ.1 := PaperLib.SSet.boundedCochainInclusion_f_apply X ℝ ℝ (m + 1) φ
    have hdφ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).d (m + 1) (m + 2) φ = 0 :=
      ConcreteCategory.congr_hom
        ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles_d (m + 1) (m + 2)) z
    have hcob : ∃ ψ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X m,
        (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).d m (m + 1) ψ = φ := by
      by_cases hne : Nonempty (X _⦋m + 1⦌)
      · obtain ⟨σ₀⟩ := hne
        let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) le_rfl
        have hsum_zero :
            (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ)) •
              PaperLib.SSet.cochainEval X σ₀ φ_u = 0 := by
          let τ₀ : X _⦋m + 2⦌ := X.σ 0 σ₀
          have hd0 : PaperLib.SSet.cochainEval X τ₀
              ((PaperLib.SSet.cochainComplex X ℝ ℝ).d (m + 1) (m + 2) φ_u) = 0 := by
            rw [hφ_u, ← PaperLib.SSet.boundedCochainComplex_d_val X ℝ ℝ (m + 1) (m + 2) φ, hdφ]
            change PaperLib.SSet.cochainEval X τ₀ (0 : (PaperLib.SSet.cochainComplex X ℝ ℝ).X _) = 0
            exact PaperLib.SSet.cochainEval_zero X τ₀
          rw [PaperLib.SSet.cochainEval_d X (n := m + 1)] at hd0
          have hfaces : ∀ i : Fin (m + 3), X.δ i τ₀ = σ₀ := fun i ↦ Subsingleton.elim _ _
          simp_rw [hfaces] at hd0
          simpa [zsmul_eq_mul, ← Finset.sum_mul] using hd0
        by_cases hm : Even m
        · have hsum1 : (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ)) = 1 := by
            rw [sum_neg_one_pow_fin (m + 2)]
            have hm2 : Even (m + 2) := by simpa [Nat.even_add] using hm
            simp [hm2]
          rw [hsum1, one_zsmul] at hsum_zero
          refine ⟨0, ?_⟩
          apply Subtype.ext
          rw [map_zero]
          refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
          change PaperLib.SSet.cochainEval X σ (0 : (PaperLib.SSet.cochainComplex X ℝ ℝ).X _) =
            PaperLib.SSet.cochainEval X σ φ.1
          rw [PaperLib.SSet.cochainEval_zero, ← hφ_u, Subsingleton.elim σ σ₀, hsum_zero]
        · let c : ℝ := PaperLib.SSet.cochainEval X σ₀ φ_u
          let ψ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X m :=
            ⟨PaperLib.SSet.mkCochain X ℝ (fun _ ↦ c),
              (PaperLib.SSet.mem_boundedCochainSubmodule X ℝ ℝ).2
                ((PaperLib.SSet.isBoundedCochain_iff X m _).2
                  ⟨‖c‖, norm_nonneg c, fun _ ↦ by
                    rw [PaperLib.SSet.cochainEval_mkCochain]⟩)⟩
          refine ⟨ψ, ?_⟩
          apply Subtype.ext
          refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
          rw [PaperLib.SSet.boundedCochainComplex_d_val,
            PaperLib.SSet.cochainEval_d X (n := m), ← hφ_u]
          have hψeval : ∀ i : Fin (m + 2), PaperLib.SSet.cochainEval X (X.δ i σ) ψ.1 = c :=
            fun i ↦ PaperLib.SSet.cochainEval_mkCochain X _ _
          simp_rw [hψeval]
          have hsum1 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ)) = 1 := by
            rw [sum_neg_one_pow_fin (m + 1)]
            have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
            simp [hm1]
          simp only [zsmul_eq_mul, ← Finset.sum_mul, ← Int.cast_sum, hsum1, Int.cast_one,
            one_mul, c, Subsingleton.elim σ σ₀]
      · refine ⟨0, ?_⟩
        apply Subtype.ext
        rw [map_zero]
        refine PaperLib.SSet.cochain_ext fun σ ↦ (hne ⟨σ⟩).elim
    obtain ⟨ψ, hψ⟩ := hcob
    have hmem : z = (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles m (m + 1) ψ := by
      apply (ModuleCat.mono_iff_injective
        ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (m + 1))).1 inferInstance
      change φ = ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles m (m + 1) ≫
        (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (m + 1)) ψ
      rw [HomologicalComplex.toCycles_i, hψ]
    rw [hmem]
    exact ConcreteCategory.congr_hom
      ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles_comp_homologyπ m (m + 1)) ψ

end BoundedCohomology

end PaperLib.BoundedCohomology
