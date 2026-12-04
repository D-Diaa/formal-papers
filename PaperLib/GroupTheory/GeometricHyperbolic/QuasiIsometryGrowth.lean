module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
public import PaperLib.GroupTheory.Growth.QuasiIsometry
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Combinatorics.Graph.Serre.Aut

import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Cayley $2$-Complexes, Finite Presentability, and the Metric Švarc–Milnor Lemma

This module develops large-scale geometric group theory foundations under standard Lean axioms:

1. **Directed Cayley Serre Graphs & Combinatorial Cayley $2$-Complexes**:
   `Group.cayleySerreGraph`, its free left `SerreGraph.Aut` action without inversions
   (`Group.cayleySerreAut`, `Group.cayleySerreAut_smul_ne_rev`), reduced-word Serre paths
   (`Group.cayleySerreWordPath`), and closed combinatorial Cayley $2$-cell boundary loops
   (`PresentedGroup.CayleyTwoCell`, `PresentedGroup.cayleyTwoCellPath`,
   `PresentedGroup.cayleyTwoCellOrbitEquiv`).
2. **Quasi-Isometry Invariance of Finite Presentability**:
   `Group.IsFinitelyPresented.of_isQuasiIsometric_withWordDist` and
   `Group.isFinitelyPresented_iff_of_isQuasiIsometric_withWordDist`.
3. **Metric Švarc–Milnor Lemma on Roughly Geodesic and Geodesic Spaces**:
   `MulAction.IsMetricallyProperSMul`, `MulAction.IsCoboundedSMul`, `MulAction.IsGeometricSMul`,
   the Švarc–Milnor generating set `MulAction.svarcMilnorGenSet`, finite symmetric generation,
   orbit quasi-isometry, coarse bridges (growth, hyperbolicity, finite presentability), plus
   positive (`Multiplicative ℤ` on `ℝ`) and sharpness (`Multiplicative ℚ` on `ℝ`) witnesses via
   `MulAction.addCastRealAction`.

Intrinsic group ends (`Group.groupEndCount`, Hopf's $\{0, 1, 2, \infty\}$ theorem) and the Chabauty
space of subgroups (`Subgroup.ChabautySpace`) are developed in the sibling modules
`PaperLib.GroupTheory.GeometricHyperbolic.GroupEnds` and
`PaperLib.GroupTheory.GeometricHyperbolic.ChabautySpace`.

## Main declarations

* `Group.cayleySerreGraph`, `Group.cayleySerreAut`, `Group.cayleySerreWordPath`,
  `PresentedGroup.CayleyTwoCell`, `PresentedGroup.cayleyTwoCellPath`,
  `PresentedGroup.cayleyTwoCellOrbitEquiv`.
* `Group.IsFinitelyPresented.of_isQuasiIsometric_withWordDist`,
  `Group.isFinitelyPresented_iff_of_isQuasiIsometric_withWordDist`.
* `MulAction.IsMetricallyProperSMul`, `MulAction.IsCoboundedSMul`, `MulAction.IsGeometricSMul`,
  `MulAction.svarcMilnorGenSet`, `MulAction.isSymmetricGeneratingSet_svarcMilnorGenSet`,
  `MulAction.IsGeometricSMul.fg`, `MulAction.isQuasiIsometry_orbit_svarcMilnorGenSet`,
  `MulAction.IsGeometricSMul.isQuasiIsometric_withWordDist`,
  `MulAction.IsGeometricSMul.isQuasiIsometric_withWordDist_of_isGeodesicSpace`,
  `MulAction.IsGeometricSMul.isGromovHyperbolic_withWordDist`,
  `MulAction.IsGeometricSMul.coarse_invariants_iff`, `MulAction.addCastRealAction`,
  `MulAction.isGeometricSMul_int_real`, `MulAction.not_isGeometricSMul_rat_real`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

/-! ### 1. Directed Cayley Serre Graph and Combinatorial Cayley $2$-Complex -/

namespace Group

section CayleySerreGraph

/-- Directed Cayley Serre graph $\Gamma(G, \iota)$ on vertex type $G$ and dart type
$G \times (S \times \mathrm{Bool})$, with $\mathrm{src}(g, (s, \varepsilon)) = g$,
$\mathrm{tgt}(g, (s, +)) = g \iota(s)$, $\mathrm{tgt}(g, (s, -)) = g \iota(s)^{-1}$, and
fixed-point-free reversal. -/
def cayleySerreGraph (G : Type*) [Group G] {S : Type*} (ι : S → G) :
    TauCeti.SerreGraph where
  V := G
  E := G × (S × Bool)
  src e := e.1
  rev e := (e.1 * cond e.2.2 (ι e.2.1) (ι e.2.1)⁻¹, (e.2.1, !e.2.2))
  rev_rev := by rintro ⟨g, s, (_ | _)⟩ <;> simp [mul_assoc]
  rev_ne := by
    rintro ⟨g, s, (_ | _)⟩ h
    · exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).2).2
    · exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).2).2

variable {G : Type*} [Group G] {S : Type*} (ι : S → G)

/-- Interpret $g \in G$ as a vertex of `Group.cayleySerreGraph G ι`. -/
def cayleySerreVert (g : G) : (cayleySerreGraph G ι).V := g

/-- Interpret $(g, (s, b))$ as a dart of `Group.cayleySerreGraph G ι`. -/
def cayleySerreDart (g : G) (s : S) (b : Bool) : (cayleySerreGraph G ι).E := (g, (s, b))

@[simp]
lemma cayleySerreGraph_src (g : G) (s : S) (b : Bool) :
    (cayleySerreGraph G ι).src (cayleySerreDart ι g s b) = cayleySerreVert ι g := rfl

@[simp]
lemma cayleySerreGraph_rev (g : G) (s : S) (b : Bool) :
    (cayleySerreGraph G ι).rev (cayleySerreDart ι g s b) =
      cayleySerreDart ι (g * cond b (ι s) (ι s)⁻¹) s (!b) := rfl

@[simp]
lemma cayleySerreGraph_tgt (g : G) (s : S) (b : Bool) :
    (cayleySerreGraph G ι).tgt (cayleySerreDart ι g s b) =
      cayleySerreVert ι (g * cond b (ι s) (ι s)⁻¹) := rfl

lemma cayleySerreGraph_tgt_true (g : G) (s : S) :
    (cayleySerreGraph G ι).tgt (cayleySerreDart ι g s true) = cayleySerreVert ι (g * ι s) := rfl

lemma cayleySerreGraph_tgt_false (g : G) (s : S) :
    (cayleySerreGraph G ι).tgt (cayleySerreDart ι g s false) =
      cayleySerreVert ι (g * (ι s)⁻¹) := rfl

/-- Bijection of `cayleySerreGraph` vertices given by left multiplication by $x \in G$. -/
def cayleySerreVertEquiv (x : G) : (cayleySerreGraph G ι).V ≃ (cayleySerreGraph G ι).V :=
  (Equiv.mulLeft x : G ≃ G)

/-- Bijection of `cayleySerreGraph` darts given by left multiplication on the $G$-coordinate. -/
def cayleySerreDartEquiv (x : G) : (cayleySerreGraph G ι).E ≃ (cayleySerreGraph G ι).E :=
  (show (G × (S × Bool)) ≃ (G × (S × Bool)) from
    { toFun := fun e ↦ (x * e.1, e.2)
      invFun := fun e ↦ (x⁻¹ * e.1, e.2)
      left_inv := fun e ↦ Prod.ext (inv_mul_cancel_left x e.1) rfl
      right_inv := fun e ↦ Prod.ext (mul_inv_cancel_left x e.1) rfl })

@[simp]
lemma cayleySerreVertEquiv_apply (x g : G) :
    cayleySerreVertEquiv ι x (cayleySerreVert ι g) = cayleySerreVert ι (x * g) := rfl

@[simp]
lemma cayleySerreDartEquiv_apply (x g : G) (s : S) (b : Bool) :
    cayleySerreDartEquiv ι x (cayleySerreDart ι g s b) = cayleySerreDart ι (x * g) s b := rfl

/-- Left translation homomorphism $G \to \mathrm{Aut}(\Gamma(G, \iota))$ acting on vertices and
darts by left multiplication on the $G$-coordinate. -/
def cayleySerreAut : G →* (cayleySerreGraph G ι).Aut where
  toFun x :=
    { equivV := cayleySerreVertEquiv ι x
      equivE := cayleySerreDartEquiv ι x
      map_src := fun ⟨_, _, _⟩ ↦ rfl
      map_rev := fun ⟨g, s, b⟩ ↦ by
        change cayleySerreDart ι (x * (g * cond b (ι s) (ι s)⁻¹)) s (!b) =
          cayleySerreDart ι (x * g * cond b (ι s) (ι s)⁻¹) s (!b)
        rw [mul_assoc] }
  map_one' := TauCeti.SerreGraph.Iso.ext (fun v : G ↦ one_mul v)
    (fun ⟨g, _⟩ ↦ Prod.ext (one_mul g) rfl)
  map_mul' x y := TauCeti.SerreGraph.Iso.ext (fun v : G ↦ mul_assoc x y v)
    (fun ⟨g, _⟩ ↦ Prod.ext (mul_assoc x y g) rfl)

@[simp]
lemma cayleySerreAut_smul_vertex (x g : G) :
    cayleySerreAut ι x • cayleySerreVert ι g = cayleySerreVert ι (x * g) :=
  rfl

@[simp]
lemma cayleySerreAut_smul_dart (x g : G) (s : S) (b : Bool) :
    cayleySerreAut ι x • cayleySerreDart ι g s b = cayleySerreDart ι (x * g) s b :=
  rfl

/-- Left multiplication by $G$ on $\Gamma(G, \iota)$ acts without dart inversions. -/
theorem cayleySerreAut_smul_ne_rev (x : G) (e : (cayleySerreGraph G ι).E) :
    cayleySerreAut ι x • e ≠ (cayleySerreGraph G ι).rev e := by
  rcases e with ⟨g, s, (_ | _)⟩
  · change cayleySerreAut ι x • cayleySerreDart ι g s false ≠
        (cayleySerreGraph G ι).rev (cayleySerreDart ι g s false)
    rw [cayleySerreAut_smul_dart, cayleySerreGraph_rev]
    intro h
    exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).2).2
  · change cayleySerreAut ι x • cayleySerreDart ι g s true ≠
        (cayleySerreGraph G ι).rev (cayleySerreDart ι g s true)
    rw [cayleySerreAut_smul_dart, cayleySerreGraph_rev]
    intro h
    exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).2).2

/-- Left multiplication by $G$ acts freely on the darts of $\Gamma(G, \iota)$. -/
theorem cayleySerreAut_smul_dart_eq_self_iff (x : G) (e : (cayleySerreGraph G ι).E) :
    cayleySerreAut ι x • e = e ↔ x = 1 := by
  rcases e with ⟨g, s, b⟩
  change cayleySerreAut ι x • cayleySerreDart ι g s b = cayleySerreDart ι g s b ↔ x = 1
  rw [cayleySerreAut_smul_dart]
  change (x * g, (s, b)) = (g, (s, b)) ↔ x = 1
  simp

/-- Serre path in $\Gamma(G, \iota)$ starting at $g$ and reading a signed-generator list
$L \in (S \times \mathrm{Bool})^*$. -/
def cayleySerreListPath :
    ∀ (g : G) (L : List (S × Bool)),
      (cayleySerreGraph G ι).Path (cayleySerreVert ι g)
        (cayleySerreVert ι (g * FreeGroup.Lift.aux ι L))
  | g, [] =>
    (Quiver.Path.nil : (cayleySerreGraph G ι).Path (cayleySerreVert ι g)
      (cayleySerreVert ι g)).cast rfl (congrArg (cayleySerreVert ι) (mul_one g).symm)
  | g, (s, b) :: L =>
    let step : @Quiver.Hom (cayleySerreGraph G ι).V (cayleySerreGraph G ι).toQuiver
        (cayleySerreVert ι g) (cayleySerreVert ι (g * cond b (ι s) (ι s)⁻¹)) :=
      ⟨cayleySerreDart ι g s b, rfl, rfl⟩
    (step.toPath.comp (cayleySerreListPath (g * cond b (ι s) (ι s)⁻¹) L)).cast rfl
      (congrArg (cayleySerreVert ι) (by simp [FreeGroup.Lift.aux, mul_assoc]))

@[simp]
lemma length_cayleySerreListPath (g : G) (L : List (S × Bool)) :
    (cayleySerreListPath ι g L).length = L.length := by
  let Γ := cayleySerreGraph G ι
  induction L generalizing g with
  | nil =>
    rw [← TauCeti.SerreGraph.Path.length_darts Γ]
    dsimp only [cayleySerreListPath]
    rw [TauCeti.SerreGraph.Path.darts_cast Γ, TauCeti.SerreGraph.Path.darts_nil Γ]
    rfl
  | cons sb L ih =>
    rcases sb with ⟨s, b⟩
    rw [← TauCeti.SerreGraph.Path.length_darts Γ]
    dsimp only [cayleySerreListPath]
    rw [TauCeti.SerreGraph.Path.darts_cast Γ, TauCeti.SerreGraph.Path.darts_comp Γ,
      TauCeti.SerreGraph.Path.darts_toPath Γ, List.length_append, List.length_singleton,
      TauCeti.SerreGraph.Path.length_darts Γ, ih, List.length_cons, Nat.add_comm]

/-- Serre path in $\Gamma(G, \iota)$ starting at $g \in G$ and reading the reduced word of
$w \in F(S)$, ending at $g \cdot \mathrm{lift}(\iota)(w)$. -/
noncomputable def cayleySerreWordPath (g : G) (w : FreeGroup S) :
    (cayleySerreGraph G ι).Path (cayleySerreVert ι g)
      (cayleySerreVert ι (g * FreeGroup.lift ι w)) := by
  classical
  have heq : cayleySerreVert ι (g * FreeGroup.Lift.aux ι w.toWord) =
      cayleySerreVert ι (g * FreeGroup.lift ι w) := by
    congr 2
    calc FreeGroup.Lift.aux ι w.toWord = FreeGroup.lift ι (FreeGroup.mk w.toWord) := rfl
      _ = FreeGroup.lift ι w := by rw [FreeGroup.mk_toWord]
  exact (cayleySerreListPath ι g w.toWord).cast rfl heq

end CayleySerreGraph

end Group

namespace PresentedGroup

section CayleyTwoComplex

variable {S : Type*} (R : Set (FreeGroup S))

/-- Every relator $r \in R$ evaluates to $1$ in `PresentedGroup R` along `PresentedGroup.of`. -/
theorem lift_of_relator_eq_one (r : R) :
    FreeGroup.lift (PresentedGroup.of (rels := R)) r.1 = 1 := by
  have hhom : FreeGroup.lift (PresentedGroup.of (rels := R)) = PresentedGroup.mk R := by ext s; rfl
  exact hhom ▸ PresentedGroup.one_of_mem r.2

/-- A combinatorial Cayley $2$-cell over a group presentation $\langle S \mid R \rangle$,
consisting of a base vertex `base : PresentedGroup R` and a relator `relator : R`. -/
@[ext]
structure CayleyTwoCell where
  /-- Base vertex of the Cayley $2$-cell in `PresentedGroup R`. -/
  base : PresentedGroup R
  /-- Relator word labeling the boundary of the Cayley $2$-cell. -/
  relator : R

/-- Closed boundary Serre path at `c.base` of a combinatorial Cayley $2$-cell
`c : CayleyTwoCell R`. -/
noncomputable def cayleyTwoCellPath (c : CayleyTwoCell R) :
    (Group.cayleySerreGraph (PresentedGroup R) (PresentedGroup.of (rels := R))).Path
      (Group.cayleySerreVert (PresentedGroup.of (rels := R)) c.base)
      (Group.cayleySerreVert (PresentedGroup.of (rels := R)) c.base) :=
  (Group.cayleySerreWordPath (PresentedGroup.of (rels := R)) c.base c.relator.1).cast rfl
    (congrArg (Group.cayleySerreVert (PresentedGroup.of (rels := R)))
      (by rw [lift_of_relator_eq_one, mul_one]))

/-- Left translation action of `PresentedGroup R` on combinatorial Cayley $2$-cells
`CayleyTwoCell R`. -/
instance instMulActionCayleyTwoCell : MulAction (PresentedGroup R) (CayleyTwoCell R) where
  smul x c := ⟨x * c.base, c.relator⟩
  one_smul c := CayleyTwoCell.ext (one_mul c.base) rfl
  mul_smul x y c := CayleyTwoCell.ext (mul_assoc x y c.base) rfl

/-- Base vertex of a left-translated combinatorial Cayley $2$-cell. -/
@[simp, grind =]
lemma smul_cayleyTwoCell_base {R : Set (FreeGroup S)} (x : PresentedGroup R)
    (c : CayleyTwoCell R) : (x • c).base = x * c.base := rfl

/-- Relator label of a left-translated combinatorial Cayley $2$-cell. -/
@[simp, grind =]
lemma smul_cayleyTwoCell_relator {R : Set (FreeGroup S)} (x : PresentedGroup R)
    (c : CayleyTwoCell R) : (x • c).relator = c.relator := rfl

/-- Explicit formula for left multiplication on `CayleyTwoCell.mk`. -/
@[simp, grind =]
lemma smul_cayleyTwoCell_mk {R : Set (FreeGroup S)} (x g : PresentedGroup R) (r : R) :
    x • (⟨g, r⟩ : CayleyTwoCell R) = ⟨x * g, r⟩ := rfl

/-- Left multiplication by `PresentedGroup R` acts freely on `CayleyTwoCell R`. -/
theorem smul_cayleyTwoCell_eq_self_iff {R : Set (FreeGroup S)} (x : PresentedGroup R)
    (c : CayleyTwoCell R) : x • c = c ↔ x = 1 := by
  rcases c with ⟨g, r⟩
  simp [CayleyTwoCell.ext_iff]

/-- The `PresentedGroup R`-orbit quotient of combinatorial Cayley $2$-cells `CayleyTwoCell R`
is canonically equivalent to the relator set $R$. -/
def cayleyTwoCellOrbitEquiv :
    MulAction.orbitRel.Quotient (PresentedGroup R) (CayleyTwoCell R) ≃ R where
  toFun := Quotient.lift CayleyTwoCell.relator
    (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, hx⟩; exact (congrArg CayleyTwoCell.relator hx).symm)
  invFun r := Quotient.mk _ ⟨1, r⟩
  left_inv q := Quotient.inductionOn q fun ⟨g, _⟩ ↦ Quotient.sound ⟨g⁻¹, by simp⟩
  right_inv _ := rfl

/-- Evaluation of `cayleyTwoCellOrbitEquiv` on the orbit class of `⟨g, r⟩`. -/
@[simp, grind =]
lemma cayleyTwoCellOrbitEquiv_mk (g : PresentedGroup R) (r : R) :
    cayleyTwoCellOrbitEquiv R (Quotient.mk _ ⟨g, r⟩) = r := rfl

end CayleyTwoComplex

end PresentedGroup

/-! ### 2. Quasi-Isometry Invariance of Finite Presentability -/

namespace Group

section QIFinitelyPresented

private lemma isQuasiIsometric_withWordDist_symmUnit {G : Type*} [Group G] (S : Set G)
    [hS : Fact (Subgroup.closure S = ⊤)] :
    let _ : Fact (Subgroup.closure (symmUnit S) = ⊤) :=
      ⟨by rw [closure_symmUnit_eq_closure]; exact hS.out⟩
    Metric.IsQuasiIsometric (WithWordDist S) (WithWordDist (symmUnit S)) := by
  let _ : Fact (Subgroup.closure (symmUnit S) = ⊤) :=
    ⟨by rw [closure_symmUnit_eq_closure]; exact hS.out⟩
  have h1 : symmUnit S ⊆ symmUnit S ^ 1 := by simp
  have h2 : S ⊆ symmUnit (symmUnit S) ^ 1 := by
    rw [pow_one]; exact (subset_symmUnit S).trans (subset_symmUnit (symmUnit S))
  exact isQuasiIsometric_withWordDist_of_bounded (A := symmUnit S) (B := S) h2 h1

private lemma finite_words_length_le {α : Type*} [Finite α] :
    ∀ k : ℕ, {w : FreeGroup α | ∃ L : List (α × Bool), L.length ≤ k ∧ FreeGroup.mk L = w}.Finite
  | 0 => (Set.finite_singleton (1 : FreeGroup α)).subset fun _ ⟨L, hlen, hw⟩ ↦
      hw ▸ List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen) ▸ rfl
  | k + 1 => by
    have ih := finite_words_length_le (α := α) k
    have hstep := (Set.toFinite (Set.univ : Set (α × Bool))).prod ih
    refine (ih.union (hstep.image fun p ↦ FreeGroup.mk [p.1] * p.2)).subset ?_
    rintro _ ⟨L, hlen, rfl⟩
    cases L with
    | nil => exact Or.inl ⟨[], Nat.zero_le k, rfl⟩
    | cons x tl =>
      exact Or.inr ⟨(x, FreeGroup.mk tl), ⟨trivial, tl, Nat.le_of_succ_le_succ hlen, rfl⟩, rfl⟩

private lemma exists_mk_length_le_of_wordLength_le {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {g : G} {k : ℕ} (hg : wordLength S g ≤ k) :
    ∃ L : List (S × Bool), L.length ≤ k ∧
      FreeGroup.lift (Subtype.val : S → G) (FreeGroup.mk L) = g := by
  have hcl : g ∈ Submonoid.closure S := by
    rw [show Submonoid.closure S = (Subgroup.closure S).toSubmonoid by
      rw [Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self], hS.closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  rcases hw with ⟨hwS, rfl⟩
  let L : List (S × Bool) := (w.pmap Subtype.mk hwS).map fun s ↦ (s, true)
  refine ⟨L, ?_, ?_⟩
  · rw [List.length_map, List.length_pmap, hlen, ← wordLength_eq_setWordLength_of_symm hS.inv_eq]
    exact hg
  · have hmap : L.map (fun x : S × Bool ↦ cond x.2 x.1.1 x.1.1⁻¹) = w := by
      dsimp only [L]
      rw [List.map_map]
      have hfn : ((fun x : S × Bool ↦ cond x.2 x.1.1 x.1.1⁻¹) ∘ fun s : S ↦ (s, true)) =
          Subtype.val := rfl
      rw [hfn, List.map_pmap, List.pmap_eq_map, List.map_id']
    rw [FreeGroup.lift_mk, hmap]

private def listPullback {S₁ S₂ G₂ : Type*} [Group G₂] (ι₂ : S₂ → G₂)
    (step : G₂ → S₂ → Bool → List (S₁ × Bool)) : G₂ → List (S₂ × Bool) → List (S₁ × Bool)
  | _, [] => []
  | y, (s, b) :: L => step y s b ++ listPullback ι₂ step (y * cond b (ι₂ s) (ι₂ s)⁻¹) L

private lemma listPullback_append {S₁ S₂ G₂ : Type*} [Group G₂] (ι₂ : S₂ → G₂)
    (step : G₂ → S₂ → Bool → List (S₁ × Bool)) (y : G₂) (L₁ L₂ : List (S₂ × Bool)) :
    listPullback ι₂ step y (L₁ ++ L₂) =
      listPullback ι₂ step y L₁ ++ listPullback ι₂ step (y * FreeGroup.Lift.aux ι₂ L₁) L₂ := by
  induction L₁ generalizing y with
  | nil => simp [listPullback, FreeGroup.Lift.aux]
  | cons sb L₁ ih =>
    rcases sb with ⟨s, b⟩
    simp [listPullback, FreeGroup.Lift.aux, ih, List.append_assoc, mul_assoc]

private lemma length_listPullback_le {S₁ S₂ G₂ : Type*} [Group G₂] (ι₂ : S₂ → G₂)
    (step : G₂ → S₂ → Bool → List (S₁ × Bool)) {B : ℕ}
    (hB : ∀ y s b, (step y s b).length ≤ B) (y : G₂) (L : List (S₂ × Bool)) :
    (listPullback ι₂ step y L).length ≤ B * L.length := by
  induction L generalizing y with
  | nil => simp [listPullback]
  | cons sb L ih =>
    rcases sb with ⟨s, b⟩
    simp only [listPullback, List.length_append, List.length_cons, Nat.mul_succ]
    linarith [hB y s b, ih (y * cond b (ι₂ s) (ι₂ s)⁻¹)]

private lemma lift_mk_listPullback {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ι₁ : S₁ → G₁) (ι₂ : S₂ → G₂) (q : G₂ → G₁)
    (step : G₂ → S₂ → Bool → List (S₁ × Bool))
    (hstep : ∀ y s b, FreeGroup.lift ι₁ (FreeGroup.mk (step y s b)) =
      (q y)⁻¹ * q (y * cond b (ι₂ s) (ι₂ s)⁻¹))
    (y : G₂) (L : List (S₂ × Bool)) :
    FreeGroup.lift ι₁ (FreeGroup.mk (listPullback ι₂ step y L)) =
      (q y)⁻¹ * q (y * FreeGroup.Lift.aux ι₂ L) := by
  induction L generalizing y with
  | nil => simp [listPullback, FreeGroup.Lift.aux]
  | cons sb L ih =>
    rcases sb with ⟨s, b⟩
    rw [listPullback, ← FreeGroup.mul_mk, map_mul, hstep, ih]
    simp only [FreeGroup.Lift.aux, List.map_cons, List.prod_cons]
    group

private lemma ker_finitelyNormallyGenerated_of_symm_qi {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {T₁ : Set G₁} {T₂ : Set G₂} (hT₁ : IsSymmetricGeneratingSet T₁) (hFin₁ : T₁.Finite)
    (hT₂ : IsSymmetricGeneratingSet T₂) (hFin₂ : T₂.Finite) [Fact (Subgroup.closure T₁ = ⊤)]
    [Fact (Subgroup.closure T₂ = ⊤)]
    (hqi : Metric.IsQuasiIsometric (WithWordDist T₁) (WithWordDist T₂))
    [Group.IsFinitelyPresented G₂] : Group.IsFinitelyPresented G₁ := by
  classical
  have : Finite T₁ := hFin₁.to_subtype
  have : Finite T₂ := hFin₂.to_subtype
  let π₁ : FreeGroup T₁ →* G₁ := FreeGroup.lift Subtype.val
  let π₂ : FreeGroup T₂ →* G₂ := FreeGroup.lift Subtype.val
  have hsurj₂ : Surjective π₂ := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Subtype.range_coe]
    exact hT₂.closure_eq_top
  obtain ⟨n₂, φ₂, hφ₂_surj, hφ₂_ker⟩ := ‹Group.IsFinitelyPresented G₂›.out
  let sec₂ : T₂ → FreeGroup (Fin n₂) := fun s ↦ (hφ₂_surj s.1).choose
  let ψ₂ : FreeGroup T₂ →* FreeGroup (Fin n₂) := FreeGroup.lift sec₂
  have hφψ : φ₂.comp ψ₂ = π₂ := FreeGroup.ext_hom _ _ fun s ↦ by
    dsimp only [MonoidHom.comp_apply, ψ₂, π₂]
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact (hφ₂_surj s.1).choose_spec
  let sec_gen : Fin n₂ → FreeGroup T₂ := fun i ↦ (hsurj₂ (φ₂ (.of i))).choose
  let θ₂ : FreeGroup (Fin n₂) →* FreeGroup T₂ := FreeGroup.lift sec_gen
  have hπθ : π₂.comp θ₂ = φ₂ := FreeGroup.ext_hom _ _ fun i ↦ by
    dsimp only [MonoidHom.comp_apply, θ₂]
    rw [FreeGroup.lift_apply_of]
    exact (hsurj₂ (φ₂ (.of i))).choose_spec
  have hker₂_fg : π₂.ker.IsFinitelyNormallyGenerated := by
    obtain ⟨R₀, hR₀_fin, hR₀_eq⟩ := hφ₂_ker
    let R_gen : Set (FreeGroup T₂) := Set.range fun s : T₂ ↦ (FreeGroup.of s)⁻¹ * θ₂ (sec₂ s)
    let R₂ : Set (FreeGroup T₂) := (θ₂ '' R₀) ∪ R_gen
    refine ⟨R₂, (hR₀_fin.image θ₂).union (Set.finite_range _), le_antisymm ?_ ?_⟩
    · refine Subgroup.normalClosure_le_normal ?_
      rintro w (⟨r, hr, rfl⟩ | ⟨s, rfl⟩)
      · have hr_ker : r ∈ φ₂.ker := hR₀_eq ▸ Subgroup.subset_normalClosure hr
        change π₂ (θ₂ r) = 1
        exact (DFunLike.congr_fun hπθ r).trans hr_ker
      · change π₂ ((FreeGroup.of s)⁻¹ * θ₂ (sec₂ s)) = 1
        rw [map_mul, map_inv, show π₂ (θ₂ (sec₂ s)) = φ₂ (sec₂ s) from
          DFunLike.congr_fun hπθ (sec₂ s), (hφ₂_surj s.1).choose_spec]
        simp [π₂]
    · intro w hw
      let N₂ := Subgroup.normalClosure R₂
      have hN₂ : N₂.Normal := Subgroup.normalClosure_normal
      have hmod : ∀ u : FreeGroup T₂, u⁻¹ * θ₂ (ψ₂ u) ∈ N₂ := fun u ↦ by
        induction u using FreeGroup.induction_on with
        | one => simp
        | of s =>
          refine Subgroup.subset_normalClosure (Or.inr ⟨s, ?_⟩)
          simp [ψ₂]
        | inv_of s ih =>
          have hc := hN₂.conj_mem _ (N₂.inv_mem ih) (FreeGroup.of s)
          have heq : FreeGroup.of s * ((FreeGroup.of s)⁻¹ * θ₂ (ψ₂ (FreeGroup.of s)))⁻¹ *
              (FreeGroup.of s)⁻¹ = ((FreeGroup.of s)⁻¹)⁻¹ * θ₂ (ψ₂ (FreeGroup.of s)⁻¹) := by
            simp only [map_inv]; group
          exact heq ▸ hc
        | mul u₁ u₂ ih₁ ih₂ =>
          have hp := N₂.mul_mem (hN₂.conj_mem _ ih₁ u₂⁻¹) ih₂
          have heq : (u₂⁻¹ * (u₁⁻¹ * θ₂ (ψ₂ u₁)) * (u₂⁻¹)⁻¹) * (u₂⁻¹ * θ₂ (ψ₂ u₂)) =
              (u₁ * u₂)⁻¹ * θ₂ (ψ₂ (u₁ * u₂)) := by simp only [map_mul]; group
          exact heq ▸ hp
      have hψw : ψ₂ w ∈ φ₂.ker := (DFunLike.congr_fun hφψ w).trans hw
      have hθψw : θ₂ (ψ₂ w) ∈ N₂ := by
        have hle : Subgroup.normalClosure R₀ ≤ N₂.comap θ₂ :=
          Subgroup.normalClosure_le_normal fun r hr ↦
            Subgroup.subset_normalClosure (Or.inl ⟨r, hr, rfl⟩)
        exact hle (hR₀_eq.symm ▸ hψw)
      have hp := N₂.mul_mem hθψw (N₂.inv_mem (hmod w))
      have heq : θ₂ (ψ₂ w) * (w⁻¹ * θ₂ (ψ₂ w))⁻¹ = w := by group
      exact heq ▸ hp
  obtain ⟨R₂, hR₂_fin, hR₂_ker⟩ := hker₂_fg
  have hR₂_1 : ∀ r ∈ R₂, π₂ r = 1 := fun r hr ↦
    MonoidHom.mem_ker.mp (hR₂_ker ▸ Subgroup.subset_normalClosure hr)
  obtain ⟨L, C, f₀, hf₀⟩ := Metric.isQuasiIsometric_iff.mp hqi
  obtain ⟨q₀, hq₀, _, hqf⟩ := hf₀.exists_quasiInverse
  let y_base : G₂ := (f₀ (.ofGroup 1)).toGroup
  let f : G₁ → G₂ := fun x ↦ y_base⁻¹ * (f₀ (.ofGroup x)).toGroup
  let q : G₂ → G₁ := fun y ↦ if y = 1 then 1 else (q₀ (.ofGroup (y_base * y))).toGroup
  have hf1 : f 1 = 1 := by simp [f, y_base]
  have hq1 : q 1 = 1 := by simp [q]
  let D₁ : ℕ := ⌈2 * L * C⌉₊
  have hqf_dist : ∀ x : G₁, wordLength T₁ ((q (f x))⁻¹ * x) ≤ D₁ := by
    intro x
    by_cases hfx : f x = 1
    · simp only [q, hfx, ↓reduceIte, inv_one, one_mul]
      have hfy : (f₀ (.ofGroup 1)).toGroup = (f₀ (.ofGroup x)).toGroup := inv_mul_eq_one.mp hfx
      have hlo := hf₀.1.le_dist (.ofGroup 1) (.ofGroup x)
      rw [← WithWordDist.ext hfy, dist_self, dist_withWordDist, wordDist_def,
        WithWordDist.toGroup_ofGroup, WithWordDist.toGroup_ofGroup, inv_one, one_mul] at hlo
      have hmul := mul_le_mul_of_nonneg_left (by linarith : L⁻¹ * (wordLength T₁ x : ℝ) ≤ C)
        hf₀.1.pos.le
      rw [mul_inv_cancel_left₀ hf₀.1.pos.ne'] at hmul
      have hle : (wordLength T₁ x : ℝ) ≤ 2 * L * C :=
        hmul.trans (by nlinarith [hf₀.1.one_le, hf₀.1.nonneg])
      exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
    · simp only [q, hfx, ↓reduceIte]
      have hyf : y_base * f x = (f₀ (.ofGroup x)).toGroup := mul_inv_cancel_left _ _
      have hd := hqf (.ofGroup x)
      rw [dist_withWordDist, wordDist_def] at hd
      have hd' : (wordLength T₁ ((q₀ (.ofGroup (y_base * f x))).toGroup⁻¹ * x) : ℝ) ≤
          2 * L * C := by simpa [hyf] using hd
      exact Nat.cast_le.mp (hd'.trans (Nat.le_ceil _))
  let K₂ : ℕ := ⌈L + C⌉₊
  have hf_step : ∀ (x : G₁) (s : T₁) (b : Bool),
      wordLength T₂ ((f x)⁻¹ * f (x * cond b s.1 s.1⁻¹)) ≤ K₂ := by
    intro x s b
    have hs_mem : cond b s.1 s.1⁻¹ ∈ T₁ := by cases b <;> [exact hT₁.inv_mem s.2; exact s.2]
    have hhi := hf₀.1.dist_le (.ofGroup x) (.ofGroup (x * cond b s.1 s.1⁻¹))
    rw [dist_withWordDist, dist_withWordDist, wordDist_def, wordDist_def] at hhi
    have hlen1 : (wordLength T₁ (x⁻¹ * (x * cond b s.1 s.1⁻¹)) : ℝ) ≤ 1 := by
      rw [inv_mul_cancel_left]; exact_mod_cast wordLength_le_one_of_mem hs_mem
    have heq2 : (f x)⁻¹ * f (x * cond b s.1 s.1⁻¹) =
        (f₀ (.ofGroup x)).toGroup⁻¹ * (f₀ (.ofGroup (x * cond b s.1 s.1⁻¹))).toGroup := by
      simp [f, mul_assoc]
    rw [← heq2] at hhi
    have hle : (wordLength T₂ ((f x)⁻¹ * f (x * cond b s.1 s.1⁻¹)) : ℝ) ≤ L + C := by
      nlinarith [hf₀.1.pos]
    exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
  let K₁ : ℕ := ⌈L + 3 * L * C⌉₊ + D₁
  have hq_step : ∀ (y : G₂) (s : T₂) (b : Bool),
      wordLength T₁ ((q y)⁻¹ * q (y * cond b s.1 s.1⁻¹)) ≤ K₁ := by
    intro y s b
    have hs_mem : cond b s.1 s.1⁻¹ ∈ T₂ := by cases b <;> [exact hT₂.inv_mem s.2; exact s.2]
    set y' : G₂ := y * cond b s.1 s.1⁻¹
    have hd0 : wordLength T₁ (q₀ (.ofGroup y_base)).toGroup ≤ D₁ := by
      have hd := hqf (.ofGroup 1)
      rw [dist_withWordDist, wordDist_def, WithWordDist.toGroup_ofGroup, mul_one,
        wordLength_inv] at hd
      have hd' : (wordLength T₁ (q₀ (.ofGroup y_base)).toGroup : ℝ) ≤ 2 * L * C := by
        simpa [y_base] using hd
      exact Nat.cast_le.mp (hd'.trans (Nat.le_ceil _))
    have hqy_dist :
        ∀ z : G₂, wordLength T₁ ((q₀ (.ofGroup (y_base * z))).toGroup⁻¹ * q z) ≤ D₁ := by
      intro z
      by_cases hz : z = 1
      · subst hz; simp only [q, ↓reduceIte, mul_one, wordLength_inv]; exact hd0
      · simp [q, hz]
    have hmid : wordLength T₁
        ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ * (q₀ (.ofGroup (y_base * y'))).toGroup) ≤
        ⌈L + 3 * L * C⌉₊ := by
      have hhi := hq₀.1.dist_le (.ofGroup (y_base * y)) (.ofGroup (y_base * y'))
      rw [dist_withWordDist, dist_withWordDist, wordDist_def, wordDist_def] at hhi
      have hlen2 : (wordLength T₂ ((y_base * y)⁻¹ * (y_base * y')) : ℝ) ≤ 1 := by
        have heq : (y_base * y)⁻¹ * (y_base * y') = cond b s.1 s.1⁻¹ := by simp [y', mul_assoc]
        rw [heq]; exact_mod_cast wordLength_le_one_of_mem hs_mem
      have hle : (wordLength T₁ ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ *
          (q₀ (.ofGroup (y_base * y'))).toGroup) : ℝ) ≤ L + 3 * L * C := by
        nlinarith [hq₀.1.pos]
      exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
    by_cases hy : y = 1
    · subst hy
      rw [hq1, inv_one, one_mul]
      by_cases hy' : y' = 1
      · rw [show q y' = 1 by simp [q, hy'], wordLength_one]; exact Nat.zero_le K₁
      · rw [show q y' = (q₀ (.ofGroup (y_base * y'))).toGroup by simp [q, hy']]
        have hmid' : wordLength T₁ ((q₀ (.ofGroup y_base)).toGroup⁻¹ *
            (q₀ (.ofGroup (y_base * y'))).toGroup) ≤ ⌈L + 3 * L * C⌉₊ := by simpa using hmid
        have hprod : (q₀ (.ofGroup (y_base * y'))).toGroup =
            (q₀ (.ofGroup y_base)).toGroup *
              ((q₀ (.ofGroup y_base)).toGroup⁻¹ * (q₀ (.ofGroup (y_base * y'))).toGroup) := by
          group
        have h3 : wordLength T₁ (q₀ (.ofGroup (y_base * y'))).toGroup ≤
            wordLength T₁ (q₀ (.ofGroup y_base)).toGroup +
              wordLength T₁ ((q₀ (.ofGroup y_base)).toGroup⁻¹ *
                (q₀ (.ofGroup (y_base * y'))).toGroup) := by
          have h := wordLength_mul_le hT₁.closure_eq_top (q₀ (.ofGroup y_base)).toGroup
            ((q₀ (.ofGroup y_base)).toGroup⁻¹ * (q₀ (.ofGroup (y_base * y'))).toGroup)
          rwa [← hprod] at h
        exact h3.trans ((Nat.add_le_add hd0 hmid').trans_eq (Nat.add_comm _ _))
    · have hqy_eq : q y = (q₀ (.ofGroup (y_base * y))).toGroup := by simp [q, hy]
      rw [hqy_eq]
      have hprod : (q₀ (.ofGroup (y_base * y))).toGroup⁻¹ * q y' =
          ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ * (q₀ (.ofGroup (y_base * y'))).toGroup) *
            ((q₀ (.ofGroup (y_base * y'))).toGroup⁻¹ * q y') := by group
      have h1 : wordLength T₁ ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ * q y') ≤
          wordLength T₁ ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ *
            (q₀ (.ofGroup (y_base * y'))).toGroup) +
            wordLength T₁ ((q₀ (.ofGroup (y_base * y'))).toGroup⁻¹ * q y') := by
        have h := wordLength_mul_le hT₁.closure_eq_top
          ((q₀ (.ofGroup (y_base * y))).toGroup⁻¹ * (q₀ (.ofGroup (y_base * y'))).toGroup)
          ((q₀ (.ofGroup (y_base * y'))).toGroup⁻¹ * q y')
        rwa [← hprod] at h
      exact h1.trans (Nat.add_le_add hmid (hqy_dist y'))
  let step₂ : G₁ → T₁ → Bool → List (T₂ × Bool) := fun x s b ↦
    (exists_mk_length_le_of_wordLength_le hT₂ (hf_step x s b)).choose
  have hstep₂_len : ∀ x s b, (step₂ x s b).length ≤ K₂ := fun x s b ↦
    (exists_mk_length_le_of_wordLength_le hT₂ (hf_step x s b)).choose_spec.1
  have hstep₂_lift : ∀ x s b,
      π₂ (FreeGroup.mk (step₂ x s b)) = (f x)⁻¹ * f (x * cond b s.1 s.1⁻¹) := fun x s b ↦
    (exists_mk_length_le_of_wordLength_le hT₂ (hf_step x s b)).choose_spec.2
  let step₁ : G₂ → T₂ → Bool → List (T₁ × Bool) := fun y s b ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hq_step y s b)).choose
  have hstep₁_len : ∀ y s b, (step₁ y s b).length ≤ K₁ := fun y s b ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hq_step y s b)).choose_spec.1
  have hstep₁_lift : ∀ y s b,
      π₁ (FreeGroup.mk (step₁ y s b)) = (q y)⁻¹ * q (y * cond b s.1 s.1⁻¹) := fun y s b ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hq_step y s b)).choose_spec.2
  let δ : G₁ → List (T₁ × Bool) := fun x ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hqf_dist x)).choose
  have hδ_len : ∀ x, (δ x).length ≤ D₁ := fun x ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hqf_dist x)).choose_spec.1
  have hδ_lift : ∀ x, π₁ (FreeGroup.mk (δ x)) = (q (f x))⁻¹ * x := fun x ↦
    (exists_mk_length_le_of_wordLength_le hT₁ (hqf_dist x)).choose_spec.2
  let M_rel : ℕ := hR₂_fin.toFinset.sup fun r ↦ r.toWord.length
  let B_max : ℕ := max (max (2 * K₁) (K₁ * M_rel)) (max D₁ (D₁ + 1 + D₁ + K₁ * K₂))
  let W₁ : Set (FreeGroup T₁) :=
    {w : FreeGroup T₁ | w ∈ π₁.ker ∧ ∃ L : List (T₁ × Bool), L.length ≤ B_max ∧ FreeGroup.mk L = w}
  have hW₁_fin : W₁.Finite := (finite_words_length_le B_max).subset fun _ hw ↦ hw.2
  have hW₁_1 : ∀ w ∈ W₁, π₁ w = 1 := fun _ hw ↦ hw.1
  refine isFinitelyPresented_of_ker_lift_le_normalClosure hFin₁ hT₁.closure_eq_top hW₁_fin hW₁_1 ?_
  let N₁ := Subgroup.normalClosure W₁
  have hN₁ : N₁.Normal := Subgroup.normalClosure_normal
  have hmem_N₁_of_len : ∀ (L : List (T₁ × Bool)), L.length ≤ B_max →
      π₁ (FreeGroup.mk L) = 1 → FreeGroup.mk L ∈ N₁ := fun L hlen h1 ↦
    Subgroup.subset_normalClosure ⟨h1, L, hlen, rfl⟩
  let pull₁ : G₂ → List (T₂ × Bool) → FreeGroup T₁ :=
    fun y L ↦ FreeGroup.mk (listPullback Subtype.val step₁ y L)
  have hpull₁_app : ∀ y L₁ L₂,
      pull₁ y (L₁ ++ L₂) = pull₁ y L₁ * pull₁ (y * FreeGroup.Lift.aux Subtype.val L₁) L₂ := by
    intro y L₁ L₂
    dsimp only [pull₁]
    rw [listPullback_append, ← FreeGroup.mul_mk]
  have hpull₁_lift : ∀ y L,
      π₁ (pull₁ y L) = (q y)⁻¹ * q (y * FreeGroup.Lift.aux Subtype.val L) :=
    lift_mk_listPullback Subtype.val Subtype.val q step₁ hstep₁_lift
  have hback₁ : ∀ (y : G₂) (s : T₂) (b : Bool),
      pull₁ y [(s, b), (s, !b)] ∈ N₁ := by
    intro y s b
    apply hmem_N₁_of_len
    · have hlen := length_listPullback_le Subtype.val step₁ hstep₁_len y [(s, b), (s, !b)]
      have h2K : K₁ * [(s, b), (s, !b)].length = 2 * K₁ := Nat.mul_comm K₁ 2
      exact (hlen.trans_eq h2K).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hpull₁_lift]
      cases b <;> simp [FreeGroup.Lift.aux]
  have hrel₁ : ∀ r ∈ R₂, ∀ y : G₂, pull₁ y r.toWord ∈ N₁ := by
    intro r hr y
    apply hmem_N₁_of_len
    · have hr_le : r.toWord.length ≤ M_rel :=
        Finset.le_sup (f := fun u : FreeGroup T₂ ↦ u.toWord.length) (hR₂_fin.mem_toFinset.mpr hr)
      have hlen := length_listPullback_le Subtype.val step₁ hstep₁_len y r.toWord
      exact (hlen.trans (Nat.mul_le_mul_left K₁ hr_le)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hpull₁_lift]
      have haux : FreeGroup.Lift.aux Subtype.val r.toWord = π₂ r := by
        calc FreeGroup.Lift.aux Subtype.val r.toWord = π₂ (FreeGroup.mk r.toWord) := rfl
          _ = π₂ r := by rw [FreeGroup.mk_toWord]
      rw [haux, hR₂_1 r hr, mul_one, inv_mul_cancel]
  have hred₁ : ∀ {L₁ L₂ : List (T₂ × Bool)}, FreeGroup.Red L₁ L₂ →
      ∀ y : G₂, (pull₁ y L₁)⁻¹ * pull₁ y L₂ ∈ N₁ := by
    intro L₁ L₂ hred
    induction hred with
    | refl => intro y; simp
    | @tail L_mid L_end _ hst ih =>
      intro y
      cases hst with
      | @not P Q s b =>
        have hstep_mem : (pull₁ y (P ++ (s, b) :: (s, !b) :: Q))⁻¹ * pull₁ y (P ++ Q) ∈ N₁ := by
          have hsplit : P ++ (s, b) :: (s, !b) :: Q = (P ++ [(s, b), (s, !b)]) ++ Q := by simp
          rw [hsplit, hpull₁_app, hpull₁_app, hpull₁_app]
          set yP := y * FreeGroup.Lift.aux Subtype.val P
          have hyP_eq : y * FreeGroup.Lift.aux Subtype.val (P ++ [(s, b), (s, !b)]) = yP := by
            cases b <;> simp [yP, FreeGroup.Lift.aux, List.prod_append]
          rw [hyP_eq]
          set B := pull₁ yP [(s, b), (s, !b)]
          have hB : B ∈ N₁ := hback₁ yP s b
          have hc : ((pull₁ y P * B) * pull₁ yP Q)⁻¹ * (pull₁ y P * pull₁ yP Q) =
              (pull₁ yP Q)⁻¹ * B⁻¹ * (pull₁ yP Q)⁻¹⁻¹ := by group
          rw [hc]
          exact hN₁.conj_mem _ (N₁.inv_mem hB) (pull₁ yP Q)⁻¹
        have hprod := N₁.mul_mem (ih y) hstep_mem
        have heq : ((pull₁ y L₁)⁻¹ * pull₁ y (P ++ (s, b) :: (s, !b) :: Q)) *
            ((pull₁ y (P ++ (s, b) :: (s, !b) :: Q))⁻¹ * pull₁ y (P ++ Q)) =
            (pull₁ y L₁)⁻¹ * pull₁ y (P ++ Q) := by group
        exact heq ▸ hprod
  have hmk₁ : ∀ {L₁ L₂ : List (T₂ × Bool)}, FreeGroup.mk L₁ = FreeGroup.mk L₂ →
      ∀ y : G₂, (pull₁ y L₁)⁻¹ * pull₁ y L₂ ∈ N₁ := by
    intro L₁ L₂ hmk y
    obtain ⟨L₃, h13, h23⟩ := FreeGroup.Red.exact.mp hmk
    have hp := N₁.mul_mem (hred₁ h13 y) (N₁.inv_mem (hred₁ h23 y))
    have heq : ((pull₁ y L₁)⁻¹ * pull₁ y L₃) * ((pull₁ y L₂)⁻¹ * pull₁ y L₃)⁻¹ =
        (pull₁ y L₁)⁻¹ * pull₁ y L₂ := by group
    exact heq ▸ hp
  have hconj_pull : ∀ (g x : FreeGroup T₂), π₂ x = 1 →
      (∀ y : G₂, pull₁ y x.toWord ∈ N₁) → ∀ y : G₂, pull₁ y (g * x * g⁻¹).toWord ∈ N₁ := by
    intro g x hx1 ih y
    have haux_x : FreeGroup.Lift.aux Subtype.val x.toWord = 1 := by
      calc FreeGroup.Lift.aux Subtype.val x.toWord = π₂ (FreeGroup.mk x.toWord) := rfl
        _ = π₂ x := by rw [FreeGroup.mk_toWord]
        _ = 1 := hx1
    let L_conj := g.toWord ++ x.toWord ++ (g⁻¹).toWord
    have hmk_eq : FreeGroup.mk L_conj = FreeGroup.mk (g * x * g⁻¹).toWord := by
      dsimp only [L_conj]
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord,
        FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    have hdiff := hmk₁ hmk_eq y
    have hL_conj_mem : pull₁ y L_conj ∈ N₁ := by
      dsimp only [L_conj]
      rw [hpull₁_app, hpull₁_app]
      set yg := y * FreeGroup.Lift.aux Subtype.val g.toWord
      have hyg_x : y * FreeGroup.Lift.aux Subtype.val (g.toWord ++ x.toWord) = yg := by
        have hprod_app : FreeGroup.Lift.aux Subtype.val (g.toWord ++ x.toWord) =
            FreeGroup.Lift.aux Subtype.val g.toWord *
              FreeGroup.Lift.aux Subtype.val x.toWord := by
          simp [FreeGroup.Lift.aux, List.prod_append]
        rw [hprod_app, haux_x, mul_one]
      rw [hyg_x]
      have hginv : pull₁ y g.toWord * pull₁ yg (g⁻¹).toWord ∈ N₁ := by
        rw [← hpull₁_app]
        have hmk_g : FreeGroup.mk (g.toWord ++ (g⁻¹).toWord) = FreeGroup.mk [] := by
          rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord, mul_inv_cancel,
            FreeGroup.one_eq_mk]
        have hinv_diff := N₁.inv_mem (hmk₁ hmk_g y)
        rwa [show pull₁ y [] = 1 from rfl, mul_one, inv_inv] at hinv_diff
      have hc := hN₁.conj_mem _ (ih yg) (pull₁ y g.toWord)
      have hp := N₁.mul_mem hc hginv
      have heq : (pull₁ y g.toWord * pull₁ yg x.toWord * (pull₁ y g.toWord)⁻¹) *
          (pull₁ y g.toWord * pull₁ yg (g⁻¹).toWord) =
          pull₁ y g.toWord * pull₁ yg x.toWord * pull₁ yg (g⁻¹).toWord := by group
      exact heq ▸ hp
    have hp := N₁.mul_mem hL_conj_mem hdiff
    have heq : pull₁ y L_conj * ((pull₁ y L_conj)⁻¹ * pull₁ y (g * x * g⁻¹).toWord) =
        pull₁ y (g * x * g⁻¹).toWord := by group
    exact heq ▸ hp
  have hker₂_pull : ∀ u ∈ Subgroup.normalClosure R₂, ∀ y : G₂, pull₁ y u.toWord ∈ N₁ := by
    intro u hu
    change u ∈ Subgroup.closure (Group.conjugatesOfSet R₂) at hu
    refine Subgroup.closure_induction
      (p := fun u _ ↦ ∀ y : G₂, pull₁ y u.toWord ∈ N₁)
      ?_ (fun y ↦ by rw [FreeGroup.toWord_one]; exact N₁.one_mem) ?_ ?_ hu
    · intro u hu_conj y
      rw [Group.mem_conjugatesOfSet_iff] at hu_conj
      rcases hu_conj with ⟨r, hr, hconj⟩
      rw [isConj_iff] at hconj
      rcases hconj with ⟨g, rfl⟩
      exact hconj_pull g r (hR₂_1 r hr) (hrel₁ r hr) y
    · intro u₁ u₂ hu₁ _ ih₁ ih₂ y
      have hu₁_cl : u₁ ∈ Subgroup.normalClosure R₂ := hu₁
      have hu₁_1 : π₂ u₁ = 1 := MonoidHom.mem_ker.mp (hR₂_ker ▸ hu₁_cl)
      have haux₁ : FreeGroup.Lift.aux Subtype.val u₁.toWord = 1 := by
        calc FreeGroup.Lift.aux Subtype.val u₁.toWord = π₂ (FreeGroup.mk u₁.toWord) := rfl
          _ = π₂ u₁ := by rw [FreeGroup.mk_toWord]
          _ = 1 := hu₁_1
      have hmk_eq : FreeGroup.mk (u₁.toWord ++ u₂.toWord) = FreeGroup.mk (u₁ * u₂).toWord := by
        rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
      have hprod : pull₁ y (u₁.toWord ++ u₂.toWord) ∈ N₁ := by
        rw [hpull₁_app, haux₁, mul_one]
        exact N₁.mul_mem (ih₁ y) (ih₂ y)
      have hp := N₁.mul_mem hprod (hmk₁ hmk_eq y)
      have heq : pull₁ y (u₁.toWord ++ u₂.toWord) *
          ((pull₁ y (u₁.toWord ++ u₂.toWord))⁻¹ * pull₁ y (u₁ * u₂).toWord) =
          pull₁ y (u₁ * u₂).toWord := by group
      exact heq ▸ hp
    · intro u hu_cl ih y
      have hu_nc : u ∈ Subgroup.normalClosure R₂ := hu_cl
      have hu1 : π₂ u = 1 := MonoidHom.mem_ker.mp (hR₂_ker ▸ hu_nc)
      have haux_u : FreeGroup.Lift.aux Subtype.val u.toWord = 1 := by
        calc FreeGroup.Lift.aux Subtype.val u.toWord = π₂ (FreeGroup.mk u.toWord) := rfl
          _ = π₂ u := by rw [FreeGroup.mk_toWord]
          _ = 1 := hu1
      have hmk_eq : FreeGroup.mk (u.toWord ++ (u⁻¹).toWord) = FreeGroup.mk [] := by
        rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord, mul_inv_cancel,
          FreeGroup.one_eq_mk]
      have hprod_inv : pull₁ y (u.toWord ++ (u⁻¹).toWord) ∈ N₁ := by
        have hinv := N₁.inv_mem (hmk₁ hmk_eq y)
        rwa [show pull₁ y [] = 1 from rfl, mul_one, inv_inv] at hinv
      rw [hpull₁_app, haux_u, mul_one] at hprod_inv
      have hp := N₁.mul_mem (N₁.inv_mem (ih y)) hprod_inv
      have heq : (pull₁ y u.toWord)⁻¹ * (pull₁ y u.toWord * pull₁ y (u⁻¹).toWord) =
          pull₁ y (u⁻¹).toWord := by group
      exact heq ▸ hp
  have hpull_ker₂ : ∀ L₂ : List (T₂ × Bool), π₂ (FreeGroup.mk L₂) = 1 → pull₁ 1 L₂ ∈ N₁ := by
    intro L₂ hL₂
    let u := FreeGroup.mk L₂
    have hu_cl : u ∈ Subgroup.normalClosure R₂ := hR₂_ker.symm ▸ MonoidHom.mem_ker.mpr hL₂
    have hu_N₁ := hker₂_pull u hu_cl 1
    have hdiff := hmk₁ (FreeGroup.mk_toWord (x := u)).symm 1
    have hp := N₁.mul_mem hu_N₁ (N₁.inv_mem hdiff)
    have heq : pull₁ 1 u.toWord * ((pull₁ 1 L₂)⁻¹ * pull₁ 1 u.toWord)⁻¹ = pull₁ 1 L₂ := by group
    exact heq ▸ hp
  have hstep_comm : ∀ (x : G₁) (s : T₁) (b : Bool),
      (pull₁ (f x) (step₂ x s b))⁻¹ *
        (FreeGroup.mk (δ x) * FreeGroup.mk [(s, b)] * (FreeGroup.mk (δ (x * cond b s.1 s.1⁻¹)))⁻¹)
        ∈ N₁ := by
    intro x s b
    set x' := x * cond b s.1 s.1⁻¹
    let L_comb : List (T₁ × Bool) :=
      FreeGroup.invRev (listPullback Subtype.val step₁ (f x) (step₂ x s b)) ++
        (δ x ++ ([(s, b)] ++ FreeGroup.invRev (δ x')))
    have hmk_comb : FreeGroup.mk L_comb =
        (pull₁ (f x) (step₂ x s b))⁻¹ *
          (FreeGroup.mk (δ x) * FreeGroup.mk [(s, b)] * (FreeGroup.mk (δ x'))⁻¹) := by
      dsimp only [L_comb, pull₁]
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
        ← FreeGroup.inv_mk, mul_assoc]
    rw [← hmk_comb]
    apply hmem_N₁_of_len
    · simp only [L_comb, List.length_append, FreeGroup.invRev_length, List.length_singleton]
      have hp_len : (listPullback Subtype.val step₁ (f x) (step₂ x s b)).length ≤ K₁ * K₂ :=
        (length_listPullback_le Subtype.val step₁ hstep₁_len (f x) (step₂ x s b)).trans
          (Nat.mul_le_mul_left K₁ (hstep₂_len x s b))
      have hd1 := hδ_len x
      have hd2 := hδ_len x'
      have hsum : (listPullback Subtype.val step₁ (f x) (step₂ x s b)).length +
          ((δ x).length + (1 + (δ x').length)) ≤ D₁ + 1 + D₁ + K₁ * K₂ := by omega
      exact hsum.trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hmk_comb, map_mul, map_inv, hpull₁_lift, map_mul, map_mul, map_inv, hδ_lift, hδ_lift]
      have haux₂ : FreeGroup.Lift.aux Subtype.val (step₂ x s b) = (f x)⁻¹ * f x' :=
        hstep₂_lift x s b
      have hs_lift : π₁ (FreeGroup.mk [(s, b)]) = cond b s.1 s.1⁻¹ := by
        cases b <;> simp [π₁, FreeGroup.lift_mk]
      rw [haux₂, mul_inv_cancel_left, hs_lift]
      dsimp only [x']
      group
  have hchain : ∀ (x : G₁) (L₁ : List (T₁ × Bool)),
      (pull₁ (f x) (listPullback Subtype.val step₂ x L₁))⁻¹ *
        (FreeGroup.mk (δ x) * FreeGroup.mk L₁ *
          (FreeGroup.mk (δ (x * FreeGroup.Lift.aux Subtype.val L₁)))⁻¹) ∈ N₁ := by
    intro x L₁
    induction L₁ generalizing x with
    | nil =>
      have h1 : pull₁ (f x) (listPullback Subtype.val step₂ x []) = 1 := rfl
      have h2 : FreeGroup.mk ([] : List (T₁ × Bool)) = 1 := rfl
      have h3 : x * FreeGroup.Lift.aux Subtype.val ([] : List (T₁ × Bool)) = x := mul_one x
      rw [h1, h2, h3, inv_one, one_mul, mul_one, mul_inv_cancel]
      exact N₁.one_mem
    | cons sb L₁ ih =>
      rcases sb with ⟨s, b⟩
      set x' := x * cond b s.1 s.1⁻¹
      rw [listPullback, hpull₁_app]
      have haux₂ : f x * FreeGroup.Lift.aux Subtype.val (step₂ x s b) = f x' := by
        have h : FreeGroup.Lift.aux Subtype.val (step₂ x s b) = (f x)⁻¹ * f x' := hstep₂_lift x s b
        rw [h, mul_inv_cancel_left]
      rw [haux₂]
      set A := pull₁ (f x) (step₂ x s b)
      set B := pull₁ (f x') (listPullback Subtype.val step₂ x' L₁)
      set Dx := FreeGroup.mk (δ x)
      set Dx' := FreeGroup.mk (δ x')
      set Dx'' := FreeGroup.mk (δ (x * FreeGroup.Lift.aux Subtype.val ((s, b) :: L₁)))
      have hx'' : x * FreeGroup.Lift.aux Subtype.val ((s, b) :: L₁) =
          x' * FreeGroup.Lift.aux Subtype.val L₁ := by
        simp [x', FreeGroup.Lift.aux, mul_assoc]
      have h1 : A⁻¹ * (Dx * FreeGroup.mk [(s, b)] * Dx'⁻¹) ∈ N₁ := hstep_comm x s b
      have h2 : B⁻¹ * (Dx' * FreeGroup.mk L₁ * Dx''⁻¹) ∈ N₁ := by
        simpa [B, Dx', Dx'', hx''] using ih x'
      have hc1 := hN₁.conj_mem _ h1 B⁻¹
      have hprod := N₁.mul_mem hc1 h2
      have hmk_cons : FreeGroup.mk ((s, b) :: L₁) = FreeGroup.mk [(s, b)] * FreeGroup.mk L₁ := rfl
      have heq : (B⁻¹ * (A⁻¹ * (Dx * FreeGroup.mk [(s, b)] * Dx'⁻¹)) * (B⁻¹)⁻¹) *
          (B⁻¹ * (Dx' * FreeGroup.mk L₁ * Dx''⁻¹)) =
          (A * B)⁻¹ * (Dx * (FreeGroup.mk [(s, b)] * FreeGroup.mk L₁) * Dx''⁻¹) := by group
      rw [hmk_cons, ← heq]
      exact hprod
  have hδ1_mem : FreeGroup.mk (δ 1) ∈ N₁ := by
    apply hmem_N₁_of_len
    · exact (hδ_len 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hδ_lift, hf1, hq1, inv_one, one_mul]
  intro w hw
  let L₁ := w.toWord
  have haux₁ : FreeGroup.Lift.aux Subtype.val L₁ = 1 := by
    calc FreeGroup.Lift.aux Subtype.val L₁ = π₁ (FreeGroup.mk L₁) := rfl
      _ = π₁ w := by rw [FreeGroup.mk_toWord]
      _ = 1 := hw
  let L₂ := listPullback Subtype.val step₂ 1 L₁
  have hL₂_1 : π₂ (FreeGroup.mk L₂) = 1 := by
    rw [lift_mk_listPullback Subtype.val Subtype.val f step₂ hstep₂_lift, haux₁, mul_one, hf1,
      inv_one, one_mul]
  have hP_mem : pull₁ 1 L₂ ∈ N₁ := hpull_ker₂ L₂ hL₂_1
  have hch_mem := hchain 1 L₁
  rw [hf1, haux₁, mul_one, FreeGroup.mk_toWord] at hch_mem
  have hconj_w : FreeGroup.mk (δ 1) * w * (FreeGroup.mk (δ 1))⁻¹ ∈ N₁ := by
    have hp := N₁.mul_mem hP_mem hch_mem
    have heq : pull₁ 1 L₂ * ((pull₁ 1 L₂)⁻¹ * (FreeGroup.mk (δ 1) * w * (FreeGroup.mk (δ 1))⁻¹)) =
        FreeGroup.mk (δ 1) * w * (FreeGroup.mk (δ 1))⁻¹ := by group
    exact heq ▸ hp
  have hw_mem := N₁.mul_mem (N₁.inv_mem hδ1_mem) (N₁.mul_mem hconj_w hδ1_mem)
  have heq_w : (FreeGroup.mk (δ 1))⁻¹ *
      ((FreeGroup.mk (δ 1) * w * (FreeGroup.mk (δ 1))⁻¹) * FreeGroup.mk (δ 1)) = w := by group
  exact heq_w ▸ hw_mem

/-- **Quasi-isometry invariance of finite presentability**: if $(G_1, d_{S_1})$ and $(G_2, d_{S_2})$
are quasi-isometric over finite generating sets $S_1, S_2$ and $G_2$ is finitely presented, then
$G_1$ is finitely presented. -/
theorem IsFinitelyPresented.of_isQuasiIsometric_withWordDist {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    [hS₁ : Fact (Subgroup.closure S₁ = ⊤)] [hS₂ : Fact (Subgroup.closure S₂ = ⊤)]
    (hqi : Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist S₂))
    [Group.IsFinitelyPresented G₂] : Group.IsFinitelyPresented G₁ := by
  let _ : Fact (Subgroup.closure (symmUnit S₁) = ⊤) :=
    ⟨by rw [closure_symmUnit_eq_closure]; exact hS₁.out⟩
  let _ : Fact (Subgroup.closure (symmUnit S₂) = ⊤) :=
    ⟨by rw [closure_symmUnit_eq_closure]; exact hS₂.out⟩
  have hT₁ : IsSymmetricGeneratingSet (symmUnit S₁) :=
    ⟨inv_symmUnit S₁, by rw [closure_symmUnit_eq_closure]; exact hS₁.out⟩
  have hT₂ : IsSymmetricGeneratingSet (symmUnit S₂) :=
    ⟨inv_symmUnit S₂, by rw [closure_symmUnit_eq_closure]; exact hS₂.out⟩
  have hFinT₁ : (symmUnit S₁).Finite :=
    ((hFin₁.union hFin₁.inv).union (Set.finite_singleton 1))
  have hFinT₂ : (symmUnit S₂).Finite :=
    ((hFin₂.union hFin₂.inv).union (Set.finite_singleton 1))
  have hqi' : Metric.IsQuasiIsometric (WithWordDist (symmUnit S₁)) (WithWordDist (symmUnit S₂)) :=
    (isQuasiIsometric_withWordDist_symmUnit S₁).symm.trans
      (hqi.trans (isQuasiIsometric_withWordDist_symmUnit S₂))
  exact ker_finitelyNormallyGenerated_of_symm_qi hT₁ hFinT₁ hT₂ hFinT₂ hqi'

/-- Bidirectional quasi-isometry invariance of `Group.IsFinitelyPresented` across word metrics over
finite generating sets. -/
theorem isFinitelyPresented_iff_of_isQuasiIsometric_withWordDist {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {S₁ : Set G₁} {S₂ : Set G₂} (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    [Fact (Subgroup.closure S₁ = ⊤)] [Fact (Subgroup.closure S₂ = ⊤)]
    (hqi : Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist S₂)) :
    Group.IsFinitelyPresented G₁ ↔ Group.IsFinitelyPresented G₂ :=
  ⟨fun _ ↦ IsFinitelyPresented.of_isQuasiIsometric_withWordDist hFin₂ hFin₁ hqi.symm,
    fun _ ↦ IsFinitelyPresented.of_isQuasiIsometric_withWordDist hFin₁ hFin₂ hqi⟩

end QIFinitelyPresented

end Group

/-! ### 3. Metric Švarc–Milnor Lemma on Roughly Geodesic and Geodesic Spaces -/

namespace MulAction

section SvarcMilnor

/-- The **orbit-return set** $\{g \in G \mid d(g \cdot x, x) \le R\}$ at basepoint $x \in X$ and
radius $R \in \mathbb{R}$. -/
def svarcMilnorGenSet (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (x₀ : X)
    (R : ℝ) : Set G :=
  {g : G | dist (g • x₀) x₀ ≤ R}

lemma svarcMilnorGenSet_def (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (x₀ : X)
    (R : ℝ) :
    svarcMilnorGenSet G x₀ R = {g : G | dist (g • x₀) x₀ ≤ R} := rfl

@[simp, grind =]
lemma mem_svarcMilnorGenSet_iff {G X : Type*} [PseudoMetricSpace X] [SMul G X] {x₀ : X} {R : ℝ}
    {g : G} :
    g ∈ svarcMilnorGenSet G x₀ R ↔ dist (g • x₀) x₀ ≤ R := Iff.rfl

/-- An action of $G$ on a pseudometric space $X$ is **metrically proper** (`IsProperSMul` at coarse
scale) if for every $x \in X$ and $R \ge 0$, $\{g \in G \mid d(g \cdot x, x) \le R\}$ is finite. -/
class IsMetricallyProperSMul (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop where
  /-- Every bounded-displacement return set at every point is finite. -/
  finite_svarcMilnorGenSet : ∀ (x : X) (R : ℝ), (svarcMilnorGenSet G x R).Finite

/-- Logical characterization of `MulAction.IsMetricallyProperSMul`. -/
@[simp, grind =]
theorem isMetricallyProperSMul_iff (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsMetricallyProperSMul G X ↔ ∀ (x : X) (R : ℝ), (svarcMilnorGenSet G x R).Finite :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An action of $G$ on a nonempty pseudometric space $X$ is **cobounded** if some orbit is
coarsely dense in $X$: $\exists x_0 \in X,\; \exists D \ge 0,\; \forall x \in X,\;
\exists g \in G,\; d(x, g \cdot x_0) \le D$. -/
class IsCoboundedSMul (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop where
  /-- Existence of a coarsely dense orbit with finite coboundedness radius $D \ge 0$. -/
  exists_cobounded_orbit : ∃ (x₀ : X) (D : ℝ), 0 ≤ D ∧ ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D

/-- Logical characterization of `MulAction.IsCoboundedSMul`. -/
@[simp, grind =]
theorem isCoboundedSMul_iff (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsCoboundedSMul G X ↔
      ∃ (x₀ : X) (D : ℝ), 0 ≤ D ∧ ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every $G$-action with `IsCoboundedSMul G X` forces `X` to be nonempty. -/
theorem IsCoboundedSMul.nonempty {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    [h : IsCoboundedSMul G X] : Nonempty X :=
  let ⟨x₀, _⟩ := h.exists_cobounded_orbit; ⟨x₀⟩

/-- Under an isometric `MulAction`, coboundedness holds around *every* basepoint $x_0 \in X$. -/
theorem IsCoboundedSMul.exists_radius_at (G : Type*) {X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] [hcob : IsCoboundedSMul G X] (x₀ : X) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D := by
  obtain ⟨y₀, D₀, hD₀, hy₀⟩ := hcob.exists_cobounded_orbit
  refine ⟨D₀ + dist y₀ x₀, by positivity, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hy₀ x
  refine ⟨g, ?_⟩
  calc dist x (g • x₀) ≤ dist x (g • y₀) + dist (g • y₀) (g • x₀) := dist_triangle _ _ _
    _ = dist x (g • y₀) + dist y₀ x₀ := by rw [dist_smul]
    _ ≤ D₀ + dist y₀ x₀ := by linarith

/-- A **geometric action** (`MulAction.IsGeometricSMul G X`) of a group $G$ on a pseudometric space
$X$ is an isometric (`IsIsometricSMul G X`), metrically proper (`IsMetricallyProperSMul G X`),
cobounded (`IsCoboundedSMul G X`) action. -/
class IsGeometricSMul (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] : Prop extends
    IsIsometricSMul G X, IsMetricallyProperSMul G X, IsCoboundedSMul G X

/-- Logical characterization of `MulAction.IsGeometricSMul`. -/
theorem isGeometricSMul_iff (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] :
    IsGeometricSMul G X ↔
      IsIsometricSMul G X ∧ IsMetricallyProperSMul G X ∧ IsCoboundedSMul G X :=
  ⟨fun h ↦ ⟨h.toIsIsometricSMul, h.toIsMetricallyProperSMul, h.toIsCoboundedSMul⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ @IsGeometricSMul.mk G X _ _ _ h₁ h₂ h₃⟩

theorem one_mem_svarcMilnorGenSet {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]
    (x₀ : X) {R : ℝ} (hR : 0 ≤ R) : (1 : G) ∈ svarcMilnorGenSet G x₀ R := by
  simpa using hR

theorem inv_svarcMilnorGenSet {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (x₀ : X) (R : ℝ) :
    (svarcMilnorGenSet G x₀ R)⁻¹ = svarcMilnorGenSet G x₀ R := by
  ext g
  simp only [Set.mem_inv, mem_svarcMilnorGenSet_iff]
  have hd : dist (g⁻¹ • x₀) x₀ = dist (g • x₀) x₀ := by
    rw [← dist_smul g, smul_inv_smul, dist_comm]
  rw [hd]

theorem symmUnit_svarcMilnorGenSet {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (x₀ : X) {R : ℝ} (hR : 0 ≤ R) :
    Group.symmUnit (svarcMilnorGenSet G x₀ R) = svarcMilnorGenSet G x₀ R := by
  rw [Group.symmUnit_def, inv_svarcMilnorGenSet, Set.union_self,
    Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr (one_mem_svarcMilnorGenSet x₀ hR))]

private lemma dist_smul_le_mul_wordLength_svarcMilnorGenSet {G X : Type*} [Group G]
    [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {x₀ : X} {R : ℝ}
    (hgen : Subgroup.closure (svarcMilnorGenSet G x₀ R) = ⊤) (g : G) :
    dist (g • x₀) x₀ ≤ R * (Group.wordLength (svarcMilnorGenSet G x₀ R) g : ℝ) := by
  have hcl : g ∈ Submonoid.closure (svarcMilnorGenSet G x₀ R) := by
    rw [show Submonoid.closure (svarcMilnorGenSet G x₀ R) =
        (Subgroup.closure (svarcMilnorGenSet G x₀ R)).toSubmonoid by
      rw [Subgroup.closure_toSubmonoid, inv_svarcMilnorGenSet, Set.union_self], hgen]
    trivial
  obtain ⟨w, ⟨hwS, rfl⟩, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  rw [Group.wordLength_eq_setWordLength_of_symm (inv_svarcMilnorGenSet x₀ R), ← hlen]
  clear hlen hcl hgen
  induction w with
  | nil => simp
  | cons a l ih =>
    have ha : dist (a • x₀) x₀ ≤ R := hwS a List.mem_cons_self
    have hl := ih fun s hs ↦ hwS s (List.mem_cons_of_mem a hs)
    rw [List.prod_cons, mul_smul, List.length_cons]
    calc dist (a • (l.prod • x₀)) x₀
        ≤ dist (a • (l.prod • x₀)) (a • x₀) + dist (a • x₀) x₀ := dist_triangle _ _ _
      _ = dist (l.prod • x₀) x₀ + dist (a • x₀) x₀ := by rw [dist_smul]
      _ ≤ R * (l.length : ℝ) + R := by linarith
      _ = R * ((l.length + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **Švarc–Milnor symmetric generation on $k$-roughly geodesic spaces**: for an isometric action
of $G$ on a $k$-roughly geodesic space $X$ whose orbit $G \cdot x_0$ is $D$-cobounded ($D \ge 0$),
every radius $R \ge 2 D + k + 1$ makes `MulAction.svarcMilnorGenSet G x₀ R` a symmetric generating
set of $G$, with explicit word-length bound
$\ell_S(g) \le N + 1 \le d(x_0, g \cdot x_0) + k + 1$. -/
theorem wordLength_le_and_closure_svarcMilnorGenSet {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {k D R : ℝ} (hrg : Metric.IsRoughlyGeodesicWith k X)
    (x₀ : X) (hD : 0 ≤ D) (hcob : ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D)
    (hR : 2 * D + k + 1 ≤ R) :
    Subgroup.closure (svarcMilnorGenSet G x₀ R) = ⊤ ∧
      ∀ g : G, (Group.wordLength (svarcMilnorGenSet G x₀ R) g : ℝ) ≤ dist x₀ (g • x₀) + k + 1 := by
  let S := svarcMilnorGenSet G x₀ R
  have hk : 0 ≤ k := hrg.1
  have hmem_len : ∀ g : G, ∃ m : ℕ, (m : ℝ) ≤ dist x₀ (g • x₀) + k + 1 ∧
      ∃ w : List G, Monoid.IsWordOver S w g ∧ w.length ≤ m := by
    intro g
    obtain ⟨N, γ, hγ0, hγN, hγstep⟩ := hrg.2 x₀ (g • x₀)
    have hN_bound : (N : ℝ) ≤ dist x₀ (g • x₀) + k := by
      have h0N := @hγstep 0 N (Nat.zero_le N) le_rfl
      rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
      have habs := (le_abs_self _).trans h0N
      linarith
    let h_seq : ℕ → G := fun i ↦
      if i = 0 then 1 else if i = N + 1 then g else (hcob (γ i)).choose
    have hh_dist : ∀ i ≤ N, dist (γ i) (h_seq i • x₀) ≤ D := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h_seq, hγ0, hD]
      · have hiN1 : i ≠ N + 1 := by omega
        simp only [h_seq, hi0, hiN1, ↓reduceIte]
        exact (hcob (γ i)).choose_spec
    have hstep_mem : ∀ i ≤ N, (h_seq i)⁻¹ * h_seq (i + 1) ∈ S := by
      intro i hi
      rw [mem_svarcMilnorGenSet_iff, mul_smul, ← dist_smul (h_seq i), smul_inv_smul]
      by_cases hiN : i = N
      · have hN1 : h_seq (i + 1) = g := by simp [h_seq, hiN]
        have hγi : γ i = g • x₀ := hiN ▸ hγN
        have hdi : dist (γ i) (h_seq i • x₀) ≤ D := hh_dist i hi
        rw [hN1, ← hγi, dist_comm, dist_comm (h_seq i • x₀) (γ i)]
        linarith
      · have hi1_le : i + 1 ≤ N := by omega
        have hd_γ : dist (γ i) (γ (i + 1)) ≤ 1 + k := by
          have hst := @hγstep i (i + 1) (Nat.le_succ i) hi1_le
          have habs := (neg_le_abs _).trans hst
          have hcast : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
          linarith
        have hd_i := hh_dist i hi
        have hd_i1 := hh_dist (i + 1) hi1_le
        have htri1 := dist_triangle (h_seq (i + 1) • x₀) (γ (i + 1)) (h_seq i • x₀)
        have htri2 := dist_triangle (γ (i + 1)) (γ i) (h_seq i • x₀)
        rw [dist_comm] at hd_i1
        rw [dist_comm (γ (i + 1)) (γ i)] at htri2
        linarith
    let w : List G := (List.range (N + 1)).map fun i ↦ (h_seq i)⁻¹ * h_seq (i + 1)
    have htele : ∀ m : ℕ, ((List.range m).map fun i ↦ (h_seq i)⁻¹ * h_seq (i + 1)).prod =
        (h_seq 0)⁻¹ * h_seq m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
          List.prod_singleton]
        group
    have hw_prod : w.prod = g := by
      dsimp only [w]
      rw [htele (N + 1)]
      simp [h_seq]
    have hw_S : ∀ s ∈ w, s ∈ S := by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨i, hi, rfl⟩
      exact hstep_mem i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))
    refine ⟨N + 1, by push_cast; linarith, w, ⟨hw_S, hw_prod⟩, ?_⟩
    simp [w]
  have hcl_top : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨_, _, w, ⟨hwS, rfl⟩, _⟩ := hmem_len g
    exact Subgroup.list_prod_mem _ fun s hs ↦ Subgroup.subset_closure (hwS s hs)
  refine ⟨hcl_top, fun g ↦ ?_⟩
  obtain ⟨m, hm_le, w, hw, hw_len⟩ := hmem_len g
  have hwl : Group.wordLength S g ≤ m := by
    rw [Group.wordLength_eq_setWordLength_of_symm (inv_svarcMilnorGenSet x₀ R)]
    exact (Monoid.setWordLength_le_length hw).trans hw_len
  exact (Nat.cast_le.mpr hwl).trans hm_le

/-- Under the hypotheses of `wordLength_le_and_closure_svarcMilnorGenSet`,
`MulAction.svarcMilnorGenSet G x₀ R` is a symmetric generating set of $G$. -/
theorem isSymmetricGeneratingSet_svarcMilnorGenSet {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {k D R : ℝ} (hrg : Metric.IsRoughlyGeodesicWith k X)
    (x₀ : X) (hD : 0 ≤ D) (hcob : ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D)
    (hR : 2 * D + k + 1 ≤ R) :
    Group.IsSymmetricGeneratingSet (svarcMilnorGenSet G x₀ R) :=
  ⟨inv_svarcMilnorGenSet x₀ R,
    (wordLength_le_and_closure_svarcMilnorGenSet hrg x₀ hD hcob hR).1⟩

/-- **Metric Švarc–Milnor quasi-isometry on a $k$-roughly geodesic space**: for an isometric action
of $G$ on a $k$-roughly geodesic space $X$ with $D$-cobounded orbit $G \cdot x_0$ and radius
$R \ge 2 D + k + 1$, the orbit map $(G, d_S) \to X$, $g \mapsto g \cdot x_0$, for
$S = \mathrm{svarcMilnorGenSet}(G, x_0, R)$ is a quasi-isometry with constants
$L = \max(1, R)$ and $C = \max(D, k + 1)$. -/
theorem isQuasiIsometry_orbit_svarcMilnorGenSet {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {k D R : ℝ} (hrg : Metric.IsRoughlyGeodesicWith k X)
    (x₀ : X) (hD : 0 ≤ D) (hcob : ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D)
    (hR : 2 * D + k + 1 ≤ R) :
    let S := svarcMilnorGenSet G x₀ R
    let _ : Fact (Subgroup.closure S = ⊤) :=
      ⟨(wordLength_le_and_closure_svarcMilnorGenSet hrg x₀ hD hcob hR).1⟩
    Metric.IsQuasiIsometry (max 1 R) (max D (k + 1))
      (fun g : Group.WithWordDist S ↦ g.toGroup • x₀) := by
  obtain ⟨hcl, hwl⟩ := wordLength_le_and_closure_svarcMilnorGenSet hrg x₀ hD hcob hR
  let S := svarcMilnorGenSet G x₀ R
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hcl⟩
  let L : ℝ := max 1 R
  let C : ℝ := max D (k + 1)
  have hL_ge1 : 1 ≤ L := le_max_left 1 R
  have hL_geR : R ≤ L := le_max_right 1 R
  have hC_nonneg : 0 ≤ C := hD.trans (le_max_left D (k + 1))
  refine Metric.isQuasiIsometry_iff.mpr
    ⟨Metric.isQuasiIsometricEmbedding_iff.mpr ⟨hL_ge1, hC_nonneg, fun x y ↦ ?_⟩, fun z ↦ ?_⟩
  · rw [Group.dist_withWordDist, Group.wordDist_def]
    set g := x.toGroup⁻¹ * y.toGroup
    have hd_lo : L⁻¹ * (Group.wordLength S g : ℝ) - C ≤ dist (x.toGroup • x₀) (y.toGroup • x₀) := by
      have hd_smul : dist (x.toGroup • x₀) (y.toGroup • x₀) = dist x₀ (g • x₀) := by
        rw [← dist_smul x.toGroup⁻¹, inv_smul_smul, ← mul_smul]
      rw [hd_smul]
      have h1 := hwl g
      have hinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
      have hmul : L⁻¹ * (Group.wordLength S g : ℝ) ≤ 1 * (Group.wordLength S g : ℝ) :=
        mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)
      have hC_ge : k + 1 ≤ C := le_max_right D (k + 1)
      linarith
    have hd_hi : dist (x.toGroup • x₀) (y.toGroup • x₀) ≤ L * (Group.wordLength S g : ℝ) + C := by
      have hd_smul : dist (x.toGroup • x₀) (y.toGroup • x₀) = dist (g • x₀) x₀ := by
        rw [← dist_smul x.toGroup⁻¹, inv_smul_smul, ← mul_smul, dist_comm]
      rw [hd_smul]
      have hup := dist_smul_le_mul_wordLength_svarcMilnorGenSet hcl g
      have hRL : R * (Group.wordLength S g : ℝ) ≤ L * (Group.wordLength S g : ℝ) :=
        mul_le_mul_of_nonneg_right hL_geR (Nat.cast_nonneg _)
      linarith
    exact ⟨hd_lo, hd_hi⟩
  · obtain ⟨g, hg⟩ := hcob z
    refine ⟨.ofGroup g, ?_⟩
    dsimp only [Group.WithWordDist.toGroup_ofGroup]
    rw [dist_comm]
    exact hg.trans (le_max_left D (k + 1))

/-- **Švarc–Milnor Lemma (finite generation)**: every group $G$ admitting a geometric action on a
roughly geodesic pseudometric space $X$ is finitely generated (`Group.FG G`). -/
theorem IsGeometricSMul.fg (G X : Type*) [Group G] [PseudoMetricSpace X]
    [Metric.IsRoughlyGeodesic X] [MulAction G X] [hgeom : IsGeometricSMul G X] :
    Group.FG G := by
  obtain ⟨k, hrg⟩ := ‹Metric.IsRoughlyGeodesic X›.exists_isRoughlyGeodesicWith
  obtain ⟨x₀, D, hD, hcob⟩ := hgeom.exists_cobounded_orbit
  let R : ℝ := 2 * D + k + 1
  have hcl := (wordLength_le_and_closure_svarcMilnorGenSet (G := G) hrg x₀ hD hcob le_rfl).1
  have hfin : (svarcMilnorGenSet G x₀ R).Finite := hgeom.finite_svarcMilnorGenSet x₀ R
  exact Group.fg_iff.mpr ⟨svarcMilnorGenSet G x₀ R, hcl, hfin⟩

private lemma exists_subset_symmUnit_pow_of_finite_gen {G : Type*} [Group G] {A B : Set G}
    (hFinA : A.Finite) (hGenB : Subgroup.closure B = ⊤) :
    ∃ m : ℕ, A ⊆ Group.symmUnit B ^ m := by
  classical
  refine ⟨hFinA.toFinset.sup (Group.wordLength B), fun a ha ↦ ?_⟩
  exact Group.mem_symmUnit_pow_of_wordLength_le (hGenB ▸ Subgroup.mem_top a)
    (Finset.le_sup (f := Group.wordLength B) (hFinA.mem_toFinset.mpr ha))

/-- **Švarc–Milnor Lemma (explicit finite generating set and word-metric quasi-isometry)**: if $G$
acts geometrically on a roughly geodesic pseudometric space $X$, then there exists a finite
symmetric generating set $S \subseteq G$ such that $(G, d_S)$ is quasi-isometric to $X$, and hence
for *every* finite generating set $T \subseteq G$, $(G, d_T)$ is quasi-isometric to $X$. -/
theorem IsGeometricSMul.isQuasiIsometric_withWordDist (X : Type*) {G : Type*} [Group G]
    [PseudoMetricSpace X] [Metric.IsRoughlyGeodesic X] [MulAction G X]
    [hgeom : IsGeometricSMul G X] {T : Set G} (hFinT : T.Finite)
    [hT : Fact (Subgroup.closure T = ⊤)] :
    Metric.IsQuasiIsometric (Group.WithWordDist T) X := by
  obtain ⟨k, hrg⟩ := ‹Metric.IsRoughlyGeodesic X›.exists_isRoughlyGeodesicWith
  obtain ⟨x₀, D, hD, hcob⟩ := hgeom.exists_cobounded_orbit
  let R : ℝ := 2 * D + k + 1
  let S := svarcMilnorGenSet G x₀ R
  have hclS := (wordLength_le_and_closure_svarcMilnorGenSet (G := G) hrg x₀ hD hcob le_rfl).1
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hclS⟩
  have hfinS : S.Finite := hgeom.finite_svarcMilnorGenSet x₀ R
  have hqi_SX : Metric.IsQuasiIsometric (Group.WithWordDist S) X :=
    (isQuasiIsometry_orbit_svarcMilnorGenSet hrg x₀ hD hcob le_rfl).isQuasiIsometric
  obtain ⟨mTS, hmTS⟩ := exists_subset_symmUnit_pow_of_finite_gen hFinT hclS
  obtain ⟨mST, hmST⟩ := exists_subset_symmUnit_pow_of_finite_gen hfinS hT.out
  exact (Group.isQuasiIsometric_withWordDist_of_bounded hmTS hmST).trans hqi_SX

/-- **Švarc–Milnor Lemma on geodesic spaces**: if $G$ acts geometrically on a geodesic pseudometric
space $X$ (`TauCeti.IsGeodesicSpace X`), then $G$ is finitely generated and $(G, d_T)$ is
quasi-isometric to $X$ for every finite generating set $T \subseteq G$. -/
theorem IsGeometricSMul.isQuasiIsometric_withWordDist_of_isGeodesicSpace (X : Type*) {G : Type*}
    [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [MulAction G X]
    [IsGeometricSMul G X] {T : Set G} (hFinT : T.Finite) [Fact (Subgroup.closure T = ⊤)] :
    Group.FG G ∧ Metric.IsQuasiIsometric (Group.WithWordDist T) X :=
  ⟨IsGeometricSMul.fg G X, IsGeometricSMul.isQuasiIsometric_withWordDist X hFinT⟩

/-- **Švarc–Milnor Gromov hyperbolicity transfer**: if $G$ acts geometrically on a roughly geodesic
Gromov-hyperbolic space $X$, then $(G, d_T)$ is Gromov hyperbolic for every finite generating set
$T \subseteq G$. -/
theorem IsGeometricSMul.isGromovHyperbolic_withWordDist (X : Type*) {G : Type*} [Group G]
    [PseudoMetricSpace X] [Metric.IsRoughlyGeodesic X] [Metric.IsGromovHyperbolic X]
    [MulAction G X] [IsGeometricSMul G X] {T : Set G} (hFinT : T.Finite)
    [Fact (Subgroup.closure T = ⊤)] :
    Metric.IsGromovHyperbolic (Group.WithWordDist T) :=
  ((IsGeometricSMul.isQuasiIsometric_withWordDist X (G := G) hFinT).isGromovHyperbolic_iff).mpr ‹_›

/-- **Švarc–Milnor coarse invariance between two groups acting geometrically on the same roughly
geodesic space**: if $G_1$ and $G_2$ both act geometrically on a roughly geodesic space $X$, then
$G_1$ and $G_2$ share polynomial growth, exponential growth, and finite presentability. -/
theorem IsGeometricSMul.coarse_invariants_iff (G₁ G₂ X : Type*) [Group G₁] [Group G₂]
    [PseudoMetricSpace X] [Metric.IsRoughlyGeodesic X] [MulAction G₁ X] [MulAction G₂ X]
    [IsGeometricSMul G₁ X] [IsGeometricSMul G₂ X] :
    (Group.HasPolynomialGrowth G₁ ↔ Group.HasPolynomialGrowth G₂) ∧
      (Group.HasExponentialGrowth G₁ ↔ Group.HasExponentialGrowth G₂) ∧
      (Group.IsFinitelyPresented G₁ ↔ Group.IsFinitelyPresented G₂) := by
  have hfg₁ : Group.FG G₁ := IsGeometricSMul.fg G₁ X
  have hfg₂ : Group.FG G₂ := IsGeometricSMul.fg G₂ X
  obtain ⟨S₁, hS₁_gen, hS₁_fin⟩ := Group.fg_iff.mp hfg₁
  obtain ⟨S₂, hS₂_gen, hS₂_fin⟩ := Group.fg_iff.mp hfg₂
  let _ : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁_gen⟩
  let _ : Fact (Subgroup.closure S₂ = ⊤) := ⟨hS₂_gen⟩
  have hqi : Metric.IsQuasiIsometric (Group.WithWordDist S₁) (Group.WithWordDist S₂) :=
    (IsGeometricSMul.isQuasiIsometric_withWordDist X hS₁_fin).trans
      (IsGeometricSMul.isQuasiIsometric_withWordDist X hS₂_fin).symm
  classical
  have hS₁_coe : Subgroup.closure ((hS₁_fin.toFinset : Finset G₁) : Set G₁) = ⊤ := by
    simpa using hS₁_gen
  have hS₂_coe : Subgroup.closure ((hS₂_fin.toFinset : Finset G₂) : Set G₂) = ⊤ := by
    simpa using hS₂_gen
  let _ : Fact (Subgroup.closure ((hS₁_fin.toFinset : Finset G₁) : Set G₁) = ⊤) := ⟨hS₁_coe⟩
  let _ : Fact (Subgroup.closure ((hS₂_fin.toFinset : Finset G₂) : Set G₂) = ⊤) := ⟨hS₂_coe⟩
  have hqi_fin : Metric.IsQuasiIsometric
      (Group.WithWordDist ((hS₁_fin.toFinset : Finset G₁) : Set G₁))
      (Group.WithWordDist ((hS₂_fin.toFinset : Finset G₂) : Set G₂)) := by
    have h1 : Metric.IsQuasiIsometric
        (Group.WithWordDist ((hS₁_fin.toFinset : Finset G₁) : Set G₁)) (Group.WithWordDist S₁) :=
      Group.isQuasiIsometric_withWordDist_of_bounded
        (by rw [pow_one, Set.Finite.coe_toFinset]; exact Group.subset_symmUnit S₁)
        (by rw [pow_one, Set.Finite.coe_toFinset]; exact Group.subset_symmUnit S₁)
    have h2 : Metric.IsQuasiIsometric (Group.WithWordDist S₂)
        (Group.WithWordDist ((hS₂_fin.toFinset : Finset G₂) : Set G₂)) :=
      Group.isQuasiIsometric_withWordDist_of_bounded
        (by rw [pow_one, Set.Finite.coe_toFinset]; exact Group.subset_symmUnit S₂)
        (by rw [pow_one, Set.Finite.coe_toFinset]; exact Group.subset_symmUnit S₂)
    exact h1.trans (hqi.trans h2)
  exact ⟨Group.hasPolynomialGrowth_iff_of_isQuasiIsometric_withWordDist hqi_fin,
    Group.hasExponentialGrowth_iff_of_isQuasiIsometric_withWordDist hqi_fin,
    Group.isFinitelyPresented_iff_of_isQuasiIsometric_withWordDist hS₁_fin hS₂_fin hqi⟩

/-- Isometric translation action of `Multiplicative A` on `ℝ` via an additive homomorphism
`castHom : A →+ ℝ`. -/
@[instance_reducible]
def addCastRealAction (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    MulAction (Multiplicative A) ℝ where
  smul g x := castHom g.toAdd + x
  one_smul x := by change castHom (1 : Multiplicative A).toAdd + x = x; simp
  mul_smul g h x := by
    change castHom (g * h).toAdd + x = castHom g.toAdd + (castHom h.toAdd + x)
    rw [toAdd_mul, map_add, add_assoc]

@[simp]
lemma addCastRealAction_smul {A : Type*} [AddGroup A] (castHom : A →+ ℝ)
    (g : Multiplicative A) (x : ℝ) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (addCastRealAction A castHom).toSMul) g x =
      castHom g.toAdd + x := rfl

private lemma addCastIsIsometricSMul (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    @IsIsometricSMul (Multiplicative A) ℝ _ (addCastRealAction A castHom).toSMul :=
  let _ : MulAction (Multiplicative A) ℝ := addCastRealAction A castHom
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ by
    change dist (castHom g.toAdd + x) (castHom g.toAdd + y) = dist x y; simp [Real.dist_eq]⟩

/-- Positive nontrivial Švarc–Milnor witness: `Multiplicative ℤ` acts geometrically by integer
translations (`addCastRealAction ℤ (Int.castAddHom ℝ)`) on the geodesic space `ℝ`. -/
theorem isGeometricSMul_int_real :
    let _ : MulAction (Multiplicative ℤ) ℝ := addCastRealAction ℤ (Int.castAddHom ℝ)
    IsGeometricSMul (Multiplicative ℤ) ℝ := by
  let _ : MulAction (Multiplicative ℤ) ℝ := addCastRealAction ℤ (Int.castAddHom ℝ)
  have hiso : IsIsometricSMul (Multiplicative ℤ) ℝ :=
    addCastIsIsometricSMul ℤ (Int.castAddHom ℝ)
  have hprop : IsMetricallyProperSMul (Multiplicative ℤ) ℝ := ⟨fun x R ↦ by
    let M : ℕ := ⌈max 0 R⌉₊
    refine ((Finset.Icc (-(M : ℤ)) M).image Multiplicative.ofAdd).finite_toSet.subset fun g hg ↦ ?_
    rw [mem_svarcMilnorGenSet_iff, Real.dist_eq] at hg
    change |(g.toAdd : ℝ) + x - x| ≤ R at hg
    rw [add_sub_cancel_right] at hg
    have hleM : |(g.toAdd : ℝ)| ≤ M :=
      hg.trans ((le_max_right 0 R).trans (Nat.le_ceil _))
    have habs := abs_le.mp hleM
    have hlo : -(M : ℤ) ≤ g.toAdd := by exact_mod_cast habs.1
    have hhi : g.toAdd ≤ M := by exact_mod_cast habs.2
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g.toAdd,
      Finset.mem_Icc.mpr ⟨hlo, hhi⟩, rfl⟩)⟩
  have hcob : IsCoboundedSMul (Multiplicative ℤ) ℝ := ⟨0, 1, zero_le_one, fun x ↦ by
    refine ⟨Multiplicative.ofAdd ⌊x⌋, ?_⟩
    rw [Real.dist_eq]
    change |x - ((⌊x⌋ : ℝ) + 0)| ≤ 1
    rw [add_zero, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]⟩
  exact @IsGeometricSMul.mk (Multiplicative ℤ) ℝ _ _ _ hiso hprop hcob

/-- Sharpness witness for metric properness in Švarc–Milnor: under rational translations
`addCastRealAction ℚ (Rat.castHom ℝ)`, `Multiplicative ℚ` acts isometrically and coboundedly
(`D = 1`) on `ℝ`, yet fails `IsMetricallyProperSMul`, fails `IsGeometricSMul`, and is not finitely
generated (`¬ Group.FG (Multiplicative ℚ)`). -/
theorem not_isGeometricSMul_rat_real :
    let _ : MulAction (Multiplicative ℚ) ℝ := addCastRealAction ℚ (Rat.castHom ℝ)
    IsIsometricSMul (Multiplicative ℚ) ℝ ∧ IsCoboundedSMul (Multiplicative ℚ) ℝ ∧
      ¬ IsMetricallyProperSMul (Multiplicative ℚ) ℝ ∧
      ¬ IsGeometricSMul (Multiplicative ℚ) ℝ ∧
      ¬ Group.FG (Multiplicative ℚ) := by
  let _ : MulAction (Multiplicative ℚ) ℝ := addCastRealAction ℚ (Rat.castHom ℝ)
  have hiso : IsIsometricSMul (Multiplicative ℚ) ℝ :=
    addCastIsIsometricSMul ℚ (Rat.castHom ℝ)
  have hcob : IsCoboundedSMul (Multiplicative ℚ) ℝ := ⟨0, 1, zero_le_one, fun x ↦ by
    refine ⟨Multiplicative.ofAdd (⌊x⌋ : ℚ), ?_⟩
    rw [Real.dist_eq]
    change |x - (((⌊x⌋ : ℚ) : ℝ) + 0)| ≤ 1
    rw [Rat.cast_intCast, add_zero, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]⟩
  have hnprop : ¬ IsMetricallyProperSMul (Multiplicative ℚ) ℝ := fun h ↦ by
    have hfin := h.finite_svarcMilnorGenSet 0 1
    let ι : ℕ → Multiplicative ℚ := fun n ↦ Multiplicative.ofAdd (1 / ((n : ℚ) + 2))
    have hinj : Injective ι := fun m n hmn ↦ by
      have hq : (1 : ℚ) / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) :=
        congrArg Multiplicative.toAdd hmn
      have hm_ne : (m : ℚ) + 2 ≠ 0 := by positivity
      have hn_ne : (n : ℚ) + 2 ≠ 0 := by positivity
      have heq : (m : ℚ) + 2 = (n : ℚ) + 2 := by
        field_simp [hm_ne, hn_ne] at hq
        linarith
      exact_mod_cast add_right_cancel heq
    have hmem : ∀ n : ℕ, ι n ∈ svarcMilnorGenSet (Multiplicative ℚ) (0 : ℝ) 1 := fun n ↦ by
      rw [mem_svarcMilnorGenSet_iff, Real.dist_eq]
      change |(((1 / ((n : ℚ) + 2) : ℚ) : ℝ) + 0) - 0| ≤ 1
      push_cast
      rw [add_zero, sub_zero, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact Set.infinite_of_injective_forall_mem hinj hmem hfin
  have hngeom : ¬ IsGeometricSMul (Multiplicative ℚ) ℝ := fun h ↦ hnprop h.toIsMetricallyProperSMul
  have hnfg : ¬ Group.FG (Multiplicative ℚ) := fun hfg ↦ by
    classical
    obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp hfg
    let S : Finset (Multiplicative ℚ) := hS₀_fin.toFinset
    let T : Finset ℚ := S.image Multiplicative.toAdd
    let D : ℕ := ∏ q ∈ T, q.den
    have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.pos
    let sub : Subgroup (Multiplicative ℚ) :=
      { carrier := {g : Multiplicative ℚ | ∃ z : ℤ, g.toAdd = (z : ℚ) / D}
        mul_mem' := by
          rintro a b ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
          exact ⟨z₁ + z₂, by rw [toAdd_mul, hz₁, hz₂]; push_cast; ring⟩
        one_mem' := ⟨0, by simp⟩
        inv_mem' := by
          rintro a ⟨z, hz⟩
          exact ⟨-z, by rw [toAdd_inv, hz]; push_cast; ring⟩ }
    have hS_sub : S₀ ⊆ (sub : Set (Multiplicative ℚ)) := by
      intro x hx
      let q : ℚ := x.toAdd
      have hqT : q ∈ T := Finset.mem_image.mpr ⟨x, hS₀_fin.mem_toFinset.mpr hx, rfl⟩
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun r ↦ r.den) hqT
      rcases hdvd with ⟨k, hk⟩
      refine ⟨q.num * (k : ℤ), ?_⟩
      have hq_eq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hk_ne : (k : ℚ) ≠ 0 := fun hk0 ↦ hD_ne (by rw [hk]; push_cast; simp [hk0])
      change q = ((q.num * (k : ℤ) : ℤ) : ℚ) / D
      have hcalc : ((q.num * (k : ℤ) : ℤ) : ℚ) / D = (q.num : ℚ) / q.den := by
        rw [hk]
        push_cast
        field_simp [hden_ne, hk_ne]
      rw [hcalc, hq_eq]
    have htop_le : (⊤ : Subgroup (Multiplicative ℚ)) ≤ sub := by
      rw [← hS₀_gen, Subgroup.closure_le]
      exact hS_sub
    have hmem_bad : Multiplicative.ofAdd ((1 : ℚ) / ((D : ℚ) + 1)) ∈ sub := htop_le trivial
    rcases hmem_bad with ⟨z, hz⟩
    have hrat_eq : (1 : ℚ) / ((D : ℚ) + 1) = (z : ℚ) / D := hz
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hD1_ne : (D : ℚ) + 1 ≠ 0 := by positivity
    have hcross : (z : ℚ) * ((D : ℚ) + 1) = (D : ℚ) := by
      field_simp [hD_ne, hD1_ne] at hrat_eq
      linarith
    have hint : z * ((D : ℤ) + 1) = (D : ℤ) := by exact_mod_cast hcross
    have hcop : IsCoprime ((D : ℤ) + 1) (D : ℤ) := ⟨1, -1, by ring⟩
    have hdvd1 : (D : ℤ) + 1 ∣ 1 := by
      have hd : (D : ℤ) + 1 ∣ (D : ℤ) := ⟨z, by linarith⟩
      exact hcop.dvd_of_dvd_mul_right (by simpa using hd)
    have hle1 : (D : ℤ) + 1 ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  exact ⟨hiso, hcob, hnprop, hngeom, hnfg⟩

end SvarcMilnor

end MulAction
