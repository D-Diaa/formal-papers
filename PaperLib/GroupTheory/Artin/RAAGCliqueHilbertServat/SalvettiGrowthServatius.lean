/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import PaperLib.Combinatorics.SimpleGraph.CliquePolynomial.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.GroupTheory.Artin.RightAngledPositive.TraceMonoid
public import PaperLib.GroupTheory.Geometric.GraphProduct.Parabolic

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.List.TakeWhile

/-!
# RAAG Cartier--Foata Growth, Salvetti Euler Characteristic, and Servatius Decomposition

This module (`namespace PaperLib.GroupTheory.Artin`) develops functoriality, Cartier--Foata
spherical growth, Salvetti Euler characteristics, and Servatius's centralizer, center, and
dominating-vertex join decomposition for right-angled Artin groups `RightAngledArtinGroup Γ` and
positive trace monoids `RightAngledArtinMonoid Γ` over arbitrary simple graphs `Γ : SimpleGraph V`,
proved under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.Artin.raagMapHom`, `PaperLib.GroupTheory.Artin.raagMapEquiv`: functorial
  group homomorphisms and isomorphisms induced by graph homomorphisms and isomorphisms.
* `PaperLib.GroupTheory.Artin.raagJoinInlHom`, `PaperLib.GroupTheory.Artin.raagJoinInrHom`,
  `PaperLib.GroupTheory.Artin.raagJoinEquivProd`: direct-product decomposition of
  `RightAngledArtinGroup (Γ₁.join Γ₂)`.
* `PaperLib.GroupTheory.Artin.raagToFinsuppInt`,
  `PaperLib.GroupTheory.Artin.raagCompleteEquivFinsupp`: exponent-sum abelianization homomorphism
  and complete-graph free abelian isomorphism.
* `PaperLib.GroupTheory.Artin.salvettiEulerChar`: Salvetti Euler characteristic
  `χ(S_Γ) = ∑ k, (-1)^k * c_k(Γ)` via `PaperLib.SimpleGraph.cliqueCount`.
* `PaperLib.GroupTheory.Artin.servatiusCentralizerEquiv`,
  `PaperLib.GroupTheory.Artin.servatiusCenterEquiv`,
  `PaperLib.GroupTheory.Artin.servatiusDominatingJoinIso`: Servatius's generator-centralizer,
  center, and dominating-vertex join splitting isomorphisms.

## Main results

* `PaperLib.GroupTheory.Artin.raagTraceNormalForm_cartierFoata_growthSeries`: Cartier--Foata
  normal form existence/uniqueness, word-length layer sum formula, and Möbius reciprocal growth
  identity `H_{A⁺(Γ)}(t) * C_Γ(-t) = 1` in `PowerSeries ℤ`.
* `PaperLib.GroupTheory.Artin.raagSalvettiEulerChar_cliquePoly_negOne`,
  `PaperLib.GroupTheory.Artin.cliquePolynomial_join`,
  `PaperLib.GroupTheory.Artin.salvettiEulerChar_join`: clique-polynomial evaluation `C_Γ(-1)` and
  formulas for edgeless graphs, complete graphs, disjoint sums, and graph joins.
* `PaperLib.GroupTheory.Artin.raag_not_mem_support_of_commute_gen`,
  `PaperLib.GroupTheory.Artin.servatius_centralizer_raagGen`,
  `PaperLib.GroupTheory.Artin.servatius_center_eq_range`,
  `PaperLib.GroupTheory.Artin.servatius_center_eq_bot_iff`,
  `PaperLib.GroupTheory.Artin.servatiusCentralizer_joinDecomposition_raag`: support obstruction to
  commuting with a standard generator and Servatius's centralizer, center, and join decomposition
  theorems.

## References

* P. Cartier and D. Foata, *Problèmes combinatoires de commutation et réarrangements*, Lecture
  Notes in Mathematics 85, Springer-Verlag, Berlin, 1969, doi:10.1007/bfb0079468.
* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603--618, doi:10.1007/bf01391833.
* H. Servatius, *Automorphisms of graph groups*, J. Algebra 126 (1989), no. 1, 34--60,
  doi:10.1016/0021-8693(89)90319-0.
* R. Charney, *An introduction to right-angled Artin groups*, Geom. Dedicata 125 (2007),
  141--158, doi:10.1007/s10711-007-9148-6.
* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society
  Monographs 32, Princeton University Press, 2008, doi:10.1515/9781400845941.

## Tags

right-angled Artin group, Cartier--Foata normal form, growth series, Salvetti complex,
clique polynomial, Servatius theorem
-/

public section

noncomputable section

namespace PaperLib.GroupTheory.Artin

open _root_.SimpleGraph
open PaperLib.SimpleGraph (cliqueFinsets mem_cliqueFinsets cliqueCount cliqueCount_def
  cliquePolynomial cliquePolynomial_def cliquePolynomial_eq_sum_cliqueCount
  cliquePolynomial_bot cliquePolynomial_top cliquePolynomial_sum)
open GroupTheory.SylowSmithArtin

variable {U V W : Type*}

/-! ### 1. Functoriality, Graph Joins, and Complete Graphs for `RightAngledArtinGroup` -/

private lemma raagGroupGen_zpow (Γ : SimpleGraph V) (v : V) (n : ℤ) :
    GraphProduct.of Γ (fun _ : V ↦ Multiplicative ℤ) v (Multiplicative.ofAdd n) =
      raagGroupGen Γ v ^ n := by
  rw [raagGroupGen_def, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]

private lemma raag_comm_hom {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {G : Type*} [Group G]
    (f₁ : RightAngledArtinGroup Γ₁ →* G) (f₂ : RightAngledArtinGroup Γ₂ →* G)
    (hc : ∀ u v, Commute (f₁ (raagGroupGen Γ₁ u)) (f₂ (raagGroupGen Γ₂ v)))
    (x : RightAngledArtinGroup Γ₁) (y : RightAngledArtinGroup Γ₂) : Commute (f₁ x) (f₂ y) := by
  induction x using GraphProduct.induction_on with
  | one => simp
  | of u g =>
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective g
    rw [raagGroupGen_zpow, map_zpow]
    induction y using GraphProduct.induction_on with
    | one => simp
    | of v k =>
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective k
      rw [raagGroupGen_zpow, map_zpow]
      exact (hc u v).zpow_zpow m n
    | mul _ _ hy₁ hy₂ => rw [map_mul]; exact hy₁.mul_right hy₂
  | mul _ _ hx₁ hx₂ => rw [map_mul]; exact hx₁.mul_left hx₂

/-- Functorial group homomorphism induced by a simple graph homomorphism `f : Γ →g Δ`. -/
def raagMapHom {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) :
    RightAngledArtinGroup Γ →* RightAngledArtinGroup Δ :=
  raagGroupLift Γ (fun v ↦ raagGroupGen Δ (f v)) fun h ↦ commute_raagGroupGen_of_adj (f.map_adj h)

/-- Definitional equation for `raagMapHom f`. -/
theorem raagMapHom_def {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) :
    raagMapHom f =
      raagGroupLift Γ (fun v ↦ raagGroupGen Δ (f v))
        (fun h ↦ commute_raagGroupGen_of_adj (f.map_adj h)) := by rfl

/-- `raagMapHom f` sends `raagGroupGen Γ v` to `raagGroupGen Δ (f v)`. -/
@[simp] theorem raagMapHom_gen {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) (v : V) :
    raagMapHom f (raagGroupGen Γ v) = raagGroupGen Δ (f v) := by
  rw [raagMapHom_def, raagGroupLift_gen]

/-- `raagMapHom` sends the identity graph homomorphism to the identity group homomorphism. -/
@[simp] theorem raagMapHom_id (Γ : SimpleGraph V) :
    raagMapHom (SimpleGraph.Hom.id : Γ →g Γ) = MonoidHom.id (RightAngledArtinGroup Γ) :=
  raagGroup_hom_ext fun v ↦ by simp

/-- `raagMapHom` respects composition of graph homomorphisms. -/
theorem raagMapHom_comp {Γ₁ : SimpleGraph U} {Γ₂ : SimpleGraph V} {Γ₃ : SimpleGraph W}
    (g : Γ₂ →g Γ₃) (f : Γ₁ →g Γ₂) :
    raagMapHom (g.comp f) = (raagMapHom g).comp (raagMapHom f) :=
  raagGroup_hom_ext fun v ↦ by simp

/-- Functorial group isomorphism induced by a simple graph isomorphism `e : Γ₁ ≃g Γ₂`. -/
def raagMapEquiv {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    RightAngledArtinGroup Γ₁ ≃* RightAngledArtinGroup Γ₂ :=
  MonoidHom.toMulEquiv (raagMapHom e.toHom) (raagMapHom e.symm.toHom)
    (raagGroup_hom_ext fun _ ↦ by simp) (raagGroup_hom_ext fun _ ↦ by simp)

/-- Definitional equation for `(raagMapEquiv e).toMonoidHom`. -/
theorem raagMapEquiv_def {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    (raagMapEquiv e).toMonoidHom = raagMapHom e.toHom := by rfl

/-- `raagMapEquiv e` maps `raagGroupGen Γ₁ v` to `raagGroupGen Γ₂ (e v)`. -/
@[simp] theorem raagMapEquiv_gen {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂)
    (v : V) : raagMapEquiv e (raagGroupGen Γ₁ v) = raagGroupGen Γ₂ (e v) :=
  raagMapHom_gen e.toHom v

/-- `(raagMapEquiv e).symm` maps `raagGroupGen Γ₂ w` to `raagGroupGen Γ₁ (e.symm w)`. -/
@[simp] theorem raagMapEquiv_symm_gen {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂)
    (w : W) : (raagMapEquiv e).symm (raagGroupGen Γ₂ w) = raagGroupGen Γ₁ (e.symm w) :=
  raagMapHom_gen e.symm.toHom w

/-- Left summand embedding `RightAngledArtinGroup Γ₁ →* RightAngledArtinGroup (Γ₁.join Γ₂)`. -/
def raagJoinInlHom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    RightAngledArtinGroup Γ₁ →* RightAngledArtinGroup (Γ₁.join Γ₂) :=
  raagMapHom (SimpleGraph.Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom

/-- Right summand embedding `RightAngledArtinGroup Γ₂ →* RightAngledArtinGroup (Γ₁.join Γ₂)`. -/
def raagJoinInrHom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    RightAngledArtinGroup Γ₂ →* RightAngledArtinGroup (Γ₁.join Γ₂) :=
  raagMapHom (SimpleGraph.Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom

/-- `raagJoinInlHom` maps `raagGroupGen Γ₁ v` to `raagGroupGen (Γ₁.join Γ₂) (.inl v)`. -/
@[simp] theorem raagJoinInlHom_gen (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    raagJoinInlHom Γ₁ Γ₂ (raagGroupGen Γ₁ v) = raagGroupGen (Γ₁.join Γ₂) (.inl v) := by
  rw [raagJoinInlHom, raagMapHom_gen]; rfl

/-- `raagJoinInrHom` maps `raagGroupGen Γ₂ w` to `raagGroupGen (Γ₁.join Γ₂) (.inr w)`. -/
@[simp] theorem raagJoinInrHom_gen (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    raagJoinInrHom Γ₁ Γ₂ (raagGroupGen Γ₂ w) = raagGroupGen (Γ₁.join Γ₂) (.inr w) := by
  rw [raagJoinInrHom, raagMapHom_gen]; rfl

/-- Canonical isomorphism between `RightAngledArtinGroup (Γ₁.join Γ₂)` and the direct product
`RightAngledArtinGroup Γ₁ × RightAngledArtinGroup Γ₂`. -/
def raagJoinEquivProd (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    RightAngledArtinGroup (Γ₁.join Γ₂) ≃*
      RightAngledArtinGroup Γ₁ × RightAngledArtinGroup Γ₂ :=
  let comm := raag_comm_hom (raagJoinInlHom Γ₁ Γ₂) (raagJoinInrHom Γ₁ Γ₂) fun v w ↦ by
    simpa using commute_raagGroupGen_of_adj (SimpleGraph.join_adj_inl_inr (G := Γ₁) (H := Γ₂) v w)
  let fwd := raagGroupLift (Γ₁.join Γ₂)
    (Sum.elim (fun v ↦ (raagGroupGen Γ₁ v, 1)) (fun w ↦ (1, raagGroupGen Γ₂ w)))
    fun {x y} h ↦ by
      rcases x with _ | _ <;> rcases y with _ | _ <;>
        exact .prod (by first | exact commute_raagGroupGen_of_adj h | simp)
          (by first | exact commute_raagGroupGen_of_adj h | simp)
  let bwd : RightAngledArtinGroup Γ₁ × RightAngledArtinGroup Γ₂ →*
      RightAngledArtinGroup (Γ₁.join Γ₂) :=
    { toFun := fun p ↦ raagJoinInlHom Γ₁ Γ₂ p.1 * raagJoinInrHom Γ₁ Γ₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc (raagJoinInlHom _ _ p.1), ← mul_assoc (raagJoinInlHom _ _ q.1),
          (comm q.1 p.2).eq]
        simp only [mul_assoc] }
  MonoidHom.toMulEquiv fwd bwd
    (raagGroup_hom_ext <| by rintro (_ | _) <;> simp [fwd, bwd])
    (MonoidHom.ext fun ⟨x, y⟩ ↦ by
      have h1 : fwd.comp (raagJoinInlHom Γ₁ Γ₂) = .inl _ _ :=
        raagGroup_hom_ext fun _ ↦ by simp [fwd]
      have h2 : fwd.comp (raagJoinInrHom Γ₁ Γ₂) = .inr _ _ :=
        raagGroup_hom_ext fun _ ↦ by simp [fwd]
      simp [bwd, ← MonoidHom.comp_apply, h1, h2])

/-- Definitional characterization of `(raagJoinEquivProd Γ₁ Γ₂).toMonoidHom`. -/
theorem raagJoinEquivProd_def (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (raagJoinEquivProd Γ₁ Γ₂).toMonoidHom =
      raagGroupLift (Γ₁.join Γ₂)
        (Sum.elim (fun v ↦ (raagGroupGen Γ₁ v, 1)) (fun w ↦ (1, raagGroupGen Γ₂ w)))
        (fun {x y} h ↦ by
          rcases x with _ | _ <;> rcases y with _ | _ <;>
            exact .prod (by first | exact commute_raagGroupGen_of_adj h | simp)
              (by first | exact commute_raagGroupGen_of_adj h | simp)) := by rfl

/-- `raagJoinEquivProd Γ₁ Γ₂` maps left-summand generators to `(raagGroupGen Γ₁ v, 1)`. -/
@[simp] theorem raagJoinEquivProd_gen_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    raagJoinEquivProd Γ₁ Γ₂ (raagGroupGen (Γ₁.join Γ₂) (.inl v)) = (raagGroupGen Γ₁ v, 1) := by
  change (raagJoinEquivProd Γ₁ Γ₂).toMonoidHom _ = _
  rw [raagJoinEquivProd_def, raagGroupLift_gen]
  rfl

/-- `raagJoinEquivProd Γ₁ Γ₂` maps right-summand generators to `(1, raagGroupGen Γ₂ w)`. -/
@[simp] theorem raagJoinEquivProd_gen_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    raagJoinEquivProd Γ₁ Γ₂ (raagGroupGen (Γ₁.join Γ₂) (.inr w)) = (1, raagGroupGen Γ₂ w) := by
  change (raagJoinEquivProd Γ₁ Γ₂).toMonoidHom _ = _
  rw [raagJoinEquivProd_def, raagGroupLift_gen]
  rfl

/-- `(raagJoinEquivProd Γ₁ Γ₂).symm p` multiplies the left and right summand images. -/
@[simp] theorem raagJoinEquivProd_symm_apply (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (p : RightAngledArtinGroup Γ₁ × RightAngledArtinGroup Γ₂) :
    (raagJoinEquivProd Γ₁ Γ₂).symm p =
      raagJoinInlHom Γ₁ Γ₂ p.1 * raagJoinInrHom Γ₁ Γ₂ p.2 := by rfl

/-- Abelianization homomorphism sending each generator `raagGroupGen Γ v` to `single v 1`. -/
def raagToFinsuppInt (Γ : SimpleGraph V) :
    RightAngledArtinGroup Γ →* Multiplicative (V →₀ ℤ) :=
  raagGroupLift Γ (fun v ↦ .ofAdd (.single v 1)) fun _ ↦ Commute.all _ _

/-- Definitional equation for `raagToFinsuppInt Γ`. -/
theorem raagToFinsuppInt_def (Γ : SimpleGraph V) :
    raagToFinsuppInt Γ =
      raagGroupLift Γ (fun v ↦ .ofAdd (.single v 1)) fun _ ↦ Commute.all _ _ := by rfl

/-- `raagToFinsuppInt Γ` maps `raagGroupGen Γ v` to `Multiplicative.ofAdd (Finsupp.single v 1)`.
-/
@[simp] theorem raagToFinsuppInt_gen (Γ : SimpleGraph V) (v : V) :
    raagToFinsuppInt Γ (raagGroupGen Γ v) = .ofAdd (Finsupp.single v 1) := by
  rw [raagToFinsuppInt_def, raagGroupLift_gen]

/-- Canonical isomorphism between `RightAngledArtinGroup (⊤ : SimpleGraph V)` and the free
abelian group `Multiplicative (V →₀ ℤ)` on arbitrary vertex types `V`. -/
def raagCompleteEquivFinsupp (V : Type*) :
    RightAngledArtinGroup (⊤ : SimpleGraph V) ≃* Multiplicative (V →₀ ℤ) :=
  have hc := raag_comm_hom (.id _) (.id _) fun x y ↦ by
    classical exact if h : x = y then h ▸ .refl _ else commute_raagGroupGen_of_adj (Γ := (⊤ : _)) h
  let _ : CommGroup (RightAngledArtinGroup (⊤ : SimpleGraph V)) := ⟨fun a b ↦ (hc a b).eq⟩
  let invH : Multiplicative (V →₀ ℤ) →* RightAngledArtinGroup (⊤ : SimpleGraph V) :=
    AddMonoidHom.toMultiplicativeLeft <|
      Finsupp.liftAddHom fun v ↦
        zmultiplesHom _ (Additive.ofMul (raagGroupGen (⊤ : SimpleGraph V) v))
  MonoidHom.toMulEquiv (raagToFinsuppInt _) invH (raagGroup_hom_ext fun _ ↦ by simp [invH])
    (by apply MonoidHom.toAdditive.injective; ext; simp [invH])

/-- `raagCompleteEquivFinsupp V` maps `raagGroupGen (⊤ : SimpleGraph V) v` to the `v`-th basis
vector. -/
@[simp] theorem raagCompleteEquivFinsupp_gen (v : V) :
    raagCompleteEquivFinsupp V (raagGroupGen (⊤ : SimpleGraph V) v) =
      .ofAdd (Finsupp.single v 1) :=
  raagToFinsuppInt_gen _ v

/-! ### 2. Cartier--Foata Normal Form and Spherical Growth Series -/

/-- **Cartier--Foata Normal Form and Möbius Reciprocal Growth Formula**: for any finite simple
graph `Γ`, every element of `RightAngledArtinMonoid Γ` admits a unique Cartier--Foata normal form
whose layer cardinalities sum to its word length, and in `PowerSeries ℤ` the monoid growth series
and alternating clique polynomial are two-sided inverses. -/
theorem raagTraceNormalForm_cartierFoata_growthSeries [Fintype V] (Γ : SimpleGraph V) :
    (∀ m : RightAngledArtinMonoid Γ,
      (∃! cs : List (Finset V),
        IsCartierFoataNormalForm Γ cs ∧ evalCartierFoata Γ cs = m) ∧
      (∀ cs : List (Finset V), IsCartierFoataNormalForm Γ cs →
        evalCartierFoata Γ cs = m → (cs.map Finset.card).sum = raagMonoidWordLength m)) ∧
    raagMonoidGrowthSeries Γ * cliqueAlternatingPoly Γ = 1 ∧
    cliqueAlternatingPoly Γ * raagMonoidGrowthSeries Γ = 1 := by
  refine ⟨fun m ↦ ⟨existsUnique_cartierFoata_normalForm Γ m, fun cs hcs hev ↦ ?_⟩,
    (mul_comm _ _).trans (cliqueAlternatingPoly_mul_growthSeries_eq_one Γ),
    cliqueAlternatingPoly_mul_growthSeries_eq_one Γ⟩
  rw [← hev, raagMonoidWordLength_evalCartierFoata hcs]

/-! ### 3. Salvetti Euler Characteristic and Graph Operations -/

/-- The Salvetti Euler characteristic `χ(S_Γ) = ∑ k, (-1)^k * c_k(Γ)` of a finite simple graph
`Γ`, defined via `PaperLib.SimpleGraph.cliqueCount`. -/
def salvettiEulerChar [Fintype V] (Γ : SimpleGraph V) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ k * (cliqueCount Γ k : ℤ)

/-- Definitional expansion of `salvettiEulerChar Γ`. -/
theorem salvettiEulerChar_def [Fintype V] (Γ : SimpleGraph V) :
    salvettiEulerChar Γ =
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ k * (cliqueCount Γ k : ℤ) := by rfl

/-- On an empty vertex type, `salvettiEulerChar Γ = 1`. -/
@[simp] theorem salvettiEulerChar_of_isEmpty [Fintype V] [IsEmpty V] (Γ : SimpleGraph V) :
    salvettiEulerChar Γ = 1 := by
  simp [salvettiEulerChar_def, Fintype.card_eq_zero]

/-- Three equivalent formulations of `salvettiEulerChar Γ`: evaluation of `cliquePolynomial Γ` at
`-1`, alternating sum over `cliqueFinsets Γ`, and sum of the first `|V| + 1` coefficients of
`cliqueAlternatingPoly Γ`. -/
theorem raagSalvettiEulerChar_cliquePoly_negOne [Fintype V] (Γ : SimpleGraph V) :
    salvettiEulerChar Γ = (cliquePolynomial Γ).eval (-1) ∧
    salvettiEulerChar Γ = ∑ K ∈ cliqueFinsets Γ, (-1 : ℤ) ^ K.card ∧
    salvettiEulerChar Γ =
      ∑ k ∈ Finset.range (Fintype.card V + 1), PowerSeries.coeff k (cliqueAlternatingPoly Γ) := by
  have h1 : (cliquePolynomial Γ).eval (-1) = salvettiEulerChar Γ := by
    rw [cliquePolynomial_eq_sum_cliqueCount Γ, Polynomial.eval_finsetSum, salvettiEulerChar_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have h2 : (cliquePolynomial Γ).eval (-1) = ∑ K ∈ cliqueFinsets Γ, (-1 : ℤ) ^ K.card := by
    rw [cliquePolynomial_def Γ, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun K _ ↦ by simp
  have h3 : salvettiEulerChar Γ =
      ∑ k ∈ Finset.range (Fintype.card V + 1), PowerSeries.coeff k (cliqueAlternatingPoly Γ) := by
    classical
    rw [salvettiEulerChar_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_cliqueAlternatingPoly, cliqueCount_def Γ]
    refine congrArg (fun n : ℕ ↦ (-1 : ℤ) ^ k * (n : ℤ)) (congrArg Finset.card ?_)
    ext K
    simp only [Finset.mem_filter, mem_cliqueFinsets Γ, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, and_comm]
  exact ⟨h1.symm, h1.symm.trans h2, h3⟩

/-- Salvetti Euler characteristic of the edgeless graph `⊥` on `V`: `1 - |V|`. -/
@[simp] theorem salvettiEulerChar_bot [Fintype V] :
    salvettiEulerChar (⊥ : SimpleGraph V) = 1 - (Fintype.card V : ℤ) := by
  rw [(raagSalvettiEulerChar_cliquePoly_negOne _).1, cliquePolynomial_bot]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_neg, mul_one]
  ring

/-- Salvetti Euler characteristic of the complete graph `⊤` on `V`: `1` if `|V| = 0`, else `0`. -/
@[simp] theorem salvettiEulerChar_top [Fintype V] :
    salvettiEulerChar (⊤ : SimpleGraph V) = if Fintype.card V = 0 then 1 else 0 := by
  rw [(raagSalvettiEulerChar_cliquePoly_negOne _).1, cliquePolynomial_top]
  simp [zero_pow_eq]

/-- Salvetti Euler characteristic of a disjoint union `Γ₁ ⊕g Γ₂`. -/
@[simp] theorem salvettiEulerChar_sum [Fintype V] [Fintype W]
    (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    salvettiEulerChar (Γ₁ ⊕g Γ₂) = salvettiEulerChar Γ₁ + salvettiEulerChar Γ₂ - 1 := by
  rw [(raagSalvettiEulerChar_cliquePoly_negOne _).1, cliquePolynomial_sum,
    (raagSalvettiEulerChar_cliquePoly_negOne Γ₁).1,
    (raagSalvettiEulerChar_cliquePoly_negOne Γ₂).1]
  simp

/-- Multiplicativity of `PaperLib.SimpleGraph.cliquePolynomial` under complete graph join
`Γ₁.join Γ₂`. -/
@[simp] theorem cliquePolynomial_join [Fintype V] [Fintype W]
    (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    cliquePolynomial (Γ₁.join Γ₂) = cliquePolynomial Γ₁ * cliquePolynomial Γ₂ := by
  classical
  simp only [cliquePolynomial_def, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (p : Finset V × Finset W) _ ↦ (p.1.map .inl).disjUnion (p.2.map .inr)
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
        cases h))
    ?_ ?_ ?_ fun _ _ ↦ by simp only [Finset.card_disjUnion, Finset.card_map, pow_add]
  · rintro ⟨U₁, U₂⟩ hp
    obtain ⟨hU₁, hU₂⟩ := Finset.mem_product.mp hp
    refine (mem_cliqueFinsets (Γ₁.join Γ₂) _).mpr fun x hx y hy hxy ↦ ?_
    simp only [Finset.coe_disjUnion, Finset.coe_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨_, hv₁, rfl⟩ | ⟨_, hw₁, rfl⟩ <;>
      rcases hy with ⟨_, hv₂, rfl⟩ | ⟨_, hw₂, rfl⟩
    exacts [SimpleGraph.join_adj_inl.mpr ((mem_cliqueFinsets Γ₁ _).mp hU₁ hv₁ hv₂
        fun h ↦ hxy (congrArg Sum.inl h)),
      SimpleGraph.join_adj_inl_inr ..,
      SimpleGraph.join_adj_inr_inl ..,
      SimpleGraph.join_adj_inr.mpr ((mem_cliqueFinsets Γ₂ _).mp hU₂ hw₁ hw₂
        fun h ↦ hxy (congrArg Sum.inr h))]
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
    ext x <;> [simpa using congrArg (Sum.inl x ∈ ·) h;
      simpa using congrArg (Sum.inr x ∈ ·) h]
  · intro U hU
    have hcl := (mem_cliqueFinsets (Γ₁.join Γ₂) _).mp hU
    refine ⟨(U.preimage .inl Sum.inl_injective.injOn, U.preimage .inr Sum.inr_injective.injOn),
      Finset.mem_product.mpr ⟨(mem_cliqueFinsets Γ₁ _).mpr fun _ ha _ hb hab ↦
        SimpleGraph.join_adj_inl.mp (hcl (by simpa using ha) (by simpa using hb)
          (by simp [hab])),
        (mem_cliqueFinsets Γ₂ _).mpr fun _ ha _ hb hab ↦
        SimpleGraph.join_adj_inr.mp (hcl (by simpa using ha) (by simpa using hb)
          (by simp [hab]))⟩,
      by ext (_ | _) <;> simp⟩

/-- Multiplicativity of `salvettiEulerChar` under complete graph join `Γ₁.join Γ₂`. -/
@[simp] theorem salvettiEulerChar_join [Fintype V] [Fintype W]
    (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    salvettiEulerChar (Γ₁.join Γ₂) = salvettiEulerChar Γ₁ * salvettiEulerChar Γ₂ := by
  rw [(raagSalvettiEulerChar_cliquePoly_negOne _).1, cliquePolynomial_join,
    (raagSalvettiEulerChar_cliquePoly_negOne Γ₁).1,
    (raagSalvettiEulerChar_cliquePoly_negOne Γ₂).1]
  simp

/-! ### 4. Servatius Centralizer, Center, and Join Decomposition -/

section ServatiusPairProjection

private abbrev IntSyl (V : Type*) := GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ)

private def isUV (u v : V) (s : IntSyl V) : Bool := by
  classical exact decide (s.1 = u ∨ s.1 = v)

@[simp] private lemma isUV_eq_true {u v : V} {s : IntSyl V} :
    isUV u v s = true ↔ s.1 = u ∨ s.1 = v := by
  classical simp [isUV]

private def sylPairProj (u v : V) (W : List (IntSyl V)) : List (IntSyl V) :=
  W.filter (isUV u v)

@[simp] private lemma sylPairProj_nil (u v : V) : sylPairProj u v [] = [] := rfl

private lemma sylPairProj_cons_mem {u v : V} {s : IntSyl V} (hs : s.1 = u ∨ s.1 = v)
    (W : List (IntSyl V)) : sylPairProj u v (s :: W) = s :: sylPairProj u v W := by
  have h : isUV u v s = true := isUV_eq_true.mpr hs
  simp [sylPairProj, h]

private lemma sylPairProj_cons_notMem {u v : V} {s : IntSyl V} (hs : ¬ (s.1 = u ∨ s.1 = v))
    (W : List (IntSyl V)) : sylPairProj u v (s :: W) = sylPairProj u v W := by
  have h : isUV u v s = false := Bool.eq_false_iff.mpr (fun ht ↦ hs (isUV_eq_true.mp ht))
  simp [sylPairProj, h]

private lemma sylPairProj_cons_right (u v : V) {s : IntSyl V} (hs : s.1 = v)
    (W : List (IntSyl V)) : sylPairProj u v (s :: W) = s :: sylPairProj u v W :=
  sylPairProj_cons_mem (.inr hs) W

@[simp] private lemma sylPairProj_append (u v : V) (W₁ W₂ : List (IntSyl V)) :
    sylPairProj u v (W₁ ++ W₂) = sylPairProj u v W₁ ++ sylPairProj u v W₂ := by
  simp [sylPairProj, List.filter_append]

private lemma sylPairProj_eq_of_shuffleEquiv {Γ : SimpleGraph V} {u v : V}
    (huv : u = v ∨ ¬ Γ.Adj u v) {W₁ W₂ : List (IntSyl V)}
    (h : GraphProduct.ShuffleEquiv Γ W₁ W₂) :
    sylPairProj u v W₁ = sylPairProj u v W₂ := by
  rw [GraphProduct.shuffleEquiv_def] at h
  induction h with
  | rel _ _ hs =>
    cases hs with
    | swap pre suf s t hadj =>
      classical
      simp only [sylPairProj_append]
      by_cases hs0 : s.1 = u ∨ s.1 = v <;> by_cases ht0 : t.1 = u ∨ t.1 = v
      · exfalso
        rcases huv with rfl | hn <;> rcases hs0 with hs0 | hs0 <;> rcases ht0 with ht0 | ht0
        exacts [hadj.ne (hs0.trans ht0.symm), hadj.ne (hs0.trans ht0.symm),
          hadj.ne (hs0.trans ht0.symm), hadj.ne (hs0.trans ht0.symm),
          hadj.ne (hs0.trans ht0.symm), hn (hs0 ▸ ht0 ▸ hadj),
          hn (hs0 ▸ ht0 ▸ hadj.symm), hadj.ne (hs0.trans ht0.symm)]
      · rw [sylPairProj_cons_mem hs0, sylPairProj_cons_notMem ht0,
          sylPairProj_cons_notMem ht0, sylPairProj_cons_mem hs0]
      · rw [sylPairProj_cons_notMem hs0, sylPairProj_cons_mem ht0,
          sylPairProj_cons_mem ht0, sylPairProj_cons_notMem hs0]
      · rw [sylPairProj_cons_notMem hs0, sylPairProj_cons_notMem ht0,
          sylPairProj_cons_notMem ht0, sylPairProj_cons_notMem hs0]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def neU (u : V) (s : IntSyl V) : Bool := by
  classical exact decide (s.1 ≠ u)

@[simp] private lemma neU_eq_true {u : V} {s : IntSyl V} : neU u s = true ↔ s.1 ≠ u := by
  classical simp [neU]

private def vExpSyl (u : V) (L : List (IntSyl V)) : ℤ :=
  ((L.takeWhile (neU u)).map fun s ↦ s.2.1.toAdd).sum

private lemma vExpSyl_cons_ne (u : V) (s : IntSyl V) (hs : s.1 ≠ u) (L : List (IntSyl V)) :
    vExpSyl u (s :: L) = s.2.1.toAdd + vExpSyl u L := by
  simp [vExpSyl, hs]

private lemma vExpSyl_append_of_mem {u : V} {L : List (IntSyl V)} (q : List (IntSyl V))
    (hu : ∃ s ∈ L, s.1 = u) : vExpSyl u (L ++ q) = vExpSyl u L := by
  suffices h : (L ++ q).takeWhile (neU u) = L.takeWhile (neU u) by
    simp only [vExpSyl, h]
  induction L with
  | nil => obtain ⟨_, hm, _⟩ := hu; cases hm
  | cons a L' ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    by_cases ha : a.1 = u
    · simp [ha]
    · simp only [neU_eq_true, ha, ne_eq, not_false_eq_true, ↓reduceIte]
      congr 1
      obtain ⟨s, hs, hsu⟩ := hu
      exact ih ⟨s, (List.mem_cons.mp hs).resolve_left (fun e ↦ ha (e ▸ hsu)), hsu⟩

private lemma shuffleStep_reverse {Γ : SimpleGraph V} {W₁ W₂ : List (IntSyl V)}
    (h : GraphProduct.ShuffleStep Γ W₁ W₂) :
    GraphProduct.ShuffleStep Γ W₁.reverse W₂.reverse := by
  cases h with
  | swap pre suf s t hadj =>
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] using
      GraphProduct.ShuffleStep.swap suf.reverse pre.reverse t s hadj.symm

private lemma shuffleEquiv_reverse_iff {Γ : SimpleGraph V} {W₁ W₂ : List (IntSyl V)} :
    GraphProduct.ShuffleEquiv Γ W₁.reverse W₂.reverse ↔
      GraphProduct.ShuffleEquiv Γ W₁ W₂ := by
  have rev : ∀ {A B : List (IntSyl V)},
      GraphProduct.ShuffleEquiv Γ A B → GraphProduct.ShuffleEquiv Γ A.reverse B.reverse := by
    intro A B h
    rw [GraphProduct.shuffleEquiv_def] at h ⊢
    induction h with
    | rel _ _ hs => exact .rel _ _ (shuffleStep_reverse hs)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact ⟨fun h ↦ by simpa using rev h, rev⟩

private lemma isReducedWord_reverse_iff {Γ : SimpleGraph V} {W : List (IntSyl V)} :
    GraphProduct.IsReducedWord Γ W.reverse ↔ GraphProduct.IsReducedWord Γ W := by
  simp only [GraphProduct.isReducedWord_iff_forall_shuffleEquiv_isChain]
  refine ⟨fun h W' hsh ↦ ?_, fun h W' hsh ↦ ?_⟩
  · have hc := h W'.reverse (shuffleEquiv_reverse_iff.mpr hsh)
    rw [List.isChain_reverse] at hc
    exact hc.imp fun _ _ hne ↦ hne.symm
  · have hc := h W'.reverse (by simpa using shuffleEquiv_reverse_iff.mp (by simpa using hsh))
    rw [List.isChain_reverse] at hc
    exact hc.imp fun _ _ hne ↦ hne.symm

private lemma ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := fun h ↦ by
  simpa using congrArg Multiplicative.toAdd h

private lemma exists_reduced_left_mul_gen {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hnadj : ¬ Γ.Adj u v) {W : List (IntSyl V)} (hW : GraphProduct.IsReducedWord Γ W) :
    ∃ W₁ : List (IntSyl V), GraphProduct.IsReducedWord Γ W₁ ∧
      GraphProduct.evalWord Γ W₁ = raagGroupGen Γ v * GraphProduct.evalWord Γ W ∧
      vExpSyl u (sylPairProj u v W₁) = vExpSyl u (sylPairProj u v W) + 1 := by
  classical
  by_cases hex : ∃ (t : IntSyl V) (Z : List (IntSyl V)),
      t.1 = v ∧ GraphProduct.ShuffleEquiv Γ W (t :: Z)
  · obtain ⟨⟨w, x, hx⟩, Z, htv, hsh⟩ := hex
    dsimp only at htv
    subst w
    have hred_tZ : GraphProduct.IsReducedWord Γ (⟨v, ⟨x, hx⟩⟩ :: Z) :=
      hsh.isReducedWord_iff.mp hW
    obtain ⟨hZ_red, hZ_no⟩ :=
      GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mp hred_tZ
    have hproj : sylPairProj u v W = ⟨v, ⟨x, hx⟩⟩ :: sylPairProj u v Z := by
      rw [sylPairProj_eq_of_shuffleEquiv (.inr hnadj) hsh, sylPairProj_cons_right u v rfl]
    have hvexp : vExpSyl u (sylPairProj u v W) = x.toAdd + vExpSyl u (sylPairProj u v Z) := by
      rw [hproj, vExpSyl_cons_ne u _ huv.symm]
    have heval : raagGroupGen Γ v * GraphProduct.evalWord Γ W =
        GraphProduct.of Γ (fun _ ↦ Multiplicative ℤ) v (Multiplicative.ofAdd 1 * x) *
          GraphProduct.evalWord Γ Z := by
      rw [hsh.evalWord_eq, GraphProduct.evalWord_cons, raagGroupGen_def, ← mul_assoc, ← map_mul]
    by_cases hx1 : Multiplicative.ofAdd (1 : ℤ) * x = 1
    · refine ⟨Z, hZ_red, ?_, ?_⟩
      · rw [heval, hx1, map_one, one_mul]
      · have h0 : (1 : ℤ) + x.toAdd = 0 := by
          simpa using congrArg Multiplicative.toAdd hx1
        omega
    · let sv' : IntSyl V := ⟨v, ⟨Multiplicative.ofAdd 1 * x, hx1⟩⟩
      refine ⟨sv' :: Z,
        GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr
          ⟨hZ_red, fun ⟨t, Z', ht, hsh''⟩ ↦ hZ_no ⟨t, Z', ht, hsh''⟩⟩, ?_, ?_⟩
      · rw [GraphProduct.evalWord_cons, heval]
      · rw [sylPairProj_cons_right u v rfl, vExpSyl_cons_ne u _ huv.symm, hvexp]
        change (Multiplicative.ofAdd 1 * x).toAdd + _ = _
        simp only [toAdd_mul, toAdd_ofAdd]
        omega
  · let sv : IntSyl V := ⟨v, ⟨Multiplicative.ofAdd 1, ofAdd_one_ne_one⟩⟩
    refine ⟨sv :: W, GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨hW, hex⟩,
      ?_, ?_⟩
    · rw [GraphProduct.evalWord_cons, raagGroupGen_def]
    · rw [sylPairProj_cons_right u v rfl, vExpSyl_cons_ne u _ huv.symm]
      change (Multiplicative.ofAdd (1 : ℤ)).toAdd + _ = _
      simp only [toAdd_ofAdd]
      omega

private lemma exists_reduced_right_mul_gen {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hnadj : ¬ Γ.Adj u v) {W : List (IntSyl V)} (hW : GraphProduct.IsReducedWord Γ W)
    (huW : ∃ s ∈ W, s.1 = u) :
    ∃ W₂ : List (IntSyl V), GraphProduct.IsReducedWord Γ W₂ ∧
      GraphProduct.evalWord Γ W₂ = GraphProduct.evalWord Γ W * raagGroupGen Γ v ∧
      vExpSyl u (sylPairProj u v W₂) = vExpSyl u (sylPairProj u v W) := by
  classical
  have hu_mem_proj : ∀ L : List (IntSyl V), (∃ s ∈ L, s.1 = u) →
      ∃ s ∈ sylPairProj u v L, s.1 = u := fun L ⟨s, hs, hsu⟩ ↦
    ⟨s, by rw [sylPairProj, List.mem_filter]; exact ⟨hs, by simp [hsu]⟩, hsu⟩
  by_cases hex : ∃ (t : IntSyl V) (Z : List (IntSyl V)),
      t.1 = v ∧ GraphProduct.ShuffleEquiv Γ W.reverse (t :: Z)
  · obtain ⟨⟨w, x, hx⟩, Z, htv, hsh⟩ := hex
    dsimp only at htv
    subst w
    have hred_tZ : GraphProduct.IsReducedWord Γ (⟨v, ⟨x, hx⟩⟩ :: Z) :=
      hsh.isReducedWord_iff.mp (isReducedWord_reverse_iff.mpr hW)
    obtain ⟨hZ_red, hZ_no⟩ :=
      GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mp hred_tZ
    have hsh' : GraphProduct.ShuffleEquiv Γ W (Z.reverse ++ [⟨v, ⟨x, hx⟩⟩]) :=
      shuffleEquiv_reverse_iff.mp (by simpa using hsh)
    have hZ'_red : GraphProduct.IsReducedWord Γ Z.reverse :=
      isReducedWord_reverse_iff.mpr hZ_red
    have huZ' : ∃ s ∈ Z.reverse, s.1 = u := by
      obtain ⟨s, hs, hsu⟩ := huW
      have hs' := hsh'.perm.mem_iff.mp hs
      rcases List.mem_append.mp hs' with hsZ | hst
      · exact ⟨s, hsZ, hsu⟩
      · exact absurd ((congrArg Sigma.fst (List.mem_singleton.mp hst)).symm.trans hsu) huv.symm
    have hproj : sylPairProj u v W = sylPairProj u v Z.reverse ++ [⟨v, ⟨x, hx⟩⟩] := by
      rw [sylPairProj_eq_of_shuffleEquiv (.inr hnadj) hsh', sylPairProj_append,
        sylPairProj_cons_right u v rfl, sylPairProj_nil]
    have hvexp : vExpSyl u (sylPairProj u v W) = vExpSyl u (sylPairProj u v Z.reverse) := by
      rw [hproj]
      exact vExpSyl_append_of_mem _ (hu_mem_proj Z.reverse huZ')
    have heval : GraphProduct.evalWord Γ W * raagGroupGen Γ v =
        GraphProduct.evalWord Γ Z.reverse *
          GraphProduct.of Γ (fun _ ↦ Multiplicative ℤ) v (x * Multiplicative.ofAdd 1) := by
      rw [hsh'.evalWord_eq, GraphProduct.evalWord_append, GraphProduct.evalWord_singleton,
        raagGroupGen_def, mul_assoc, ← map_mul]
    by_cases hx1 : x * Multiplicative.ofAdd (1 : ℤ) = 1
    · refine ⟨Z.reverse, hZ'_red, ?_, hvexp.symm⟩
      rw [heval, hx1, map_one, mul_one]
    · let sv' : IntSyl V := ⟨v, ⟨x * Multiplicative.ofAdd 1, hx1⟩⟩
      have hsv'_red : GraphProduct.IsReducedWord Γ (sv' :: Z) :=
        GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr
          ⟨hZ_red, fun ⟨t, Z', ht, hsh''⟩ ↦ hZ_no ⟨t, Z', ht, hsh''⟩⟩
      have hW₂_red : GraphProduct.IsReducedWord Γ (Z.reverse ++ [sv']) :=
        isReducedWord_reverse_iff.mp <| by simpa using hsv'_red
      refine ⟨Z.reverse ++ [sv'], hW₂_red, ?_, ?_⟩
      · rw [GraphProduct.evalWord_append, GraphProduct.evalWord_singleton, heval]
      · rw [sylPairProj_append, sylPairProj_cons_right u v rfl, sylPairProj_nil]
        exact (vExpSyl_append_of_mem _ (hu_mem_proj Z.reverse huZ')).trans hvexp.symm
  · let sv : IntSyl V := ⟨v, ⟨Multiplicative.ofAdd 1, ofAdd_one_ne_one⟩⟩
    have hW₂_red : GraphProduct.IsReducedWord Γ (W ++ [sv]) :=
      isReducedWord_reverse_iff.mp <| by
        simpa using GraphProduct.isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr
          ⟨isReducedWord_reverse_iff.mpr hW, hex⟩
    refine ⟨W ++ [sv], hW₂_red, ?_, ?_⟩
    · rw [GraphProduct.evalWord_append, GraphProduct.evalWord_singleton, raagGroupGen_def]
    · rw [sylPairProj_append, sylPairProj_cons_right u v rfl, sylPairProj_nil]
      exact vExpSyl_append_of_mem _ (hu_mem_proj W huW)

end ServatiusPairProjection

/-- Support obstruction to commuting with a standard generator `raagGroupGen Γ v`: if `u ≠ v` and
`¬ Γ.Adj u v`, then `u ∉ GraphProduct.support g` whenever `Commute (raagGroupGen Γ v) g`. -/
theorem raag_not_mem_support_of_commute_gen {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hnadj : ¬ Γ.Adj u v) {g : RightAngledArtinGroup Γ} (hcomm : Commute (raagGroupGen Γ v) g) :
    u ∉ GraphProduct.support g := by
  intro hu
  obtain ⟨W, hW, rfl⟩ := GraphProduct.exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [GraphProduct.support_evalWord_of_isReducedWord hW, GraphProduct.mem_wordSupport_iff] at hu
  obtain ⟨W₁, hW₁_red, hW₁_eq, hv₁⟩ := exists_reduced_left_mul_gen huv hnadj hW
  obtain ⟨W₂, hW₂_red, hW₂_eq, hv₂⟩ := exists_reduced_right_mul_gen huv hnadj hW hu
  have hsh : GraphProduct.ShuffleEquiv Γ W₁ W₂ :=
    (GraphProduct.evalWord_eq_evalWord_iff hW₁_red hW₂_red).mp
      (hW₁_eq.trans (hcomm.eq.trans hW₂_eq.symm))
  have hv := congrArg (vExpSyl u) (sylPairProj_eq_of_shuffleEquiv (.inr hnadj) hsh)
  omega

private lemma comm_induce {Γ : SimpleGraph V} {U : Set V} {a : RightAngledArtinGroup Γ}
    (ha : ∀ u : U, Commute a (raagGroupGen Γ u.1)) (y : RightAngledArtinGroup (Γ.induce U)) :
    Commute a (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) U y) := by
  induction y using GraphProduct.induction_on with
  | one => simp
  | of w k =>
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective k
    rw [GraphProduct.induceHom_of (G := fun _ ↦ Multiplicative ℤ), raagGroupGen_zpow]
    exact (ha w).zpow_right n
  | mul _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂

/-- **Servatius Centralizer Theorem**: the centralizer of `raagGroupGen Γ v` in
`RightAngledArtinGroup Γ` equals the parabolic subgroup on `insert v (Γ.neighborSet v)`. -/
theorem servatius_centralizer_raagGen (Γ : SimpleGraph V) (v : V) :
    Subgroup.centralizer {raagGroupGen Γ v} =
      (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) (insert v (Γ.neighborSet v))).range := by
  ext g
  rw [Subgroup.mem_centralizer_iff, MonoidHom.mem_range]
  have hmem : (∃ x, GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ)
      (insert v (Γ.neighborSet v)) x = g) ↔
      (GraphProduct.support g : Set V) ⊆ insert v (Γ.neighborSet v) :=
    (GraphProduct.mem_parabolicSubgroup_def (G := fun _ ↦ Multiplicative ℤ)).symm.trans
      GraphProduct.mem_parabolicSubgroup_iff_support_subset
  rw [hmem]
  refine ⟨fun h u hu ↦ by_contra fun hn ↦ raag_not_mem_support_of_commute_gen (fun h0 ↦ hn
    (by subst h0; exact Set.mem_insert ..)) (fun ha ↦ hn (Set.mem_insert_of_mem v ha.symm))
    (h _ rfl) hu, fun hs x hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨y, rfl⟩ := GraphProduct.mem_parabolicSubgroup_def.mp
    (GraphProduct.mem_parabolicSubgroup_iff_support_subset.mpr hs)
  exact (comm_induce (fun w ↦ (Set.mem_insert_iff.mp w.2).elim (fun h0 ↦ by rw [h0])
    fun ha ↦ commute_raagGroupGen_of_adj ha) y).eq

private lemma sg_gen {Γ : SimpleGraph V} {U : Set V} {H : Subgroup (RightAngledArtinGroup Γ)}
    (hH : H = (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) U).range) (u : U)
    (hu : raagGroupGen Γ u.1 ∈ H) :
    (MonoidHom.ofInjective (GraphProduct.induceHom_injective Γ (fun _ ↦ Multiplicative ℤ) U)).symm
      ((MulEquiv.subgroupCongr hH) ⟨raagGroupGen Γ u.1, hu⟩) = raagGroupGen (Γ.induce U) u := by
  apply (MonoidHom.ofInjective
    (GraphProduct.induceHom_injective Γ (fun _ ↦ Multiplicative ℤ) U)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change raagGroupGen Γ u.1 =
    GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) U (raagGroupGen (Γ.induce U) u)
  rw [raagGroupGen_def, raagGroupGen_def, GraphProduct.induceHom_of]

/-- Canonical isomorphism `Subgroup.centralizer {raagGroupGen Γ v} ≃* Multiplicative ℤ ×
RightAngledArtinGroup (Γ.induce (Γ.neighborSet v))` built directly from
`SimpleGraph.GraphProduct.closedStarEquivProd`. -/
def servatiusCentralizerEquiv (Γ : SimpleGraph V) (v : V) :
    Subgroup.centralizer {raagGroupGen Γ v} ≃*
      Multiplicative ℤ × RightAngledArtinGroup (Γ.induce (Γ.neighborSet v)) :=
  (MulEquiv.subgroupCongr (servatius_centralizer_raagGen Γ v)).trans
    ((MonoidHom.ofInjective (GraphProduct.induceHom_injective Γ _ _)).symm.trans
      (GraphProduct.closedStarEquivProd Γ (fun _ ↦ Multiplicative ℤ) v))

/-- `(servatiusCentralizerEquiv Γ v).symm (.ofAdd 1, 1)` equals `raagGroupGen Γ v` in the ambient
group. -/
@[simp] theorem servatiusCentralizerEquiv_symm_ofAdd_one_one (Γ : SimpleGraph V) (v : V) :
    ((servatiusCentralizerEquiv Γ v).symm (.ofAdd 1, 1)).1 = raagGroupGen Γ v := by
  have hm : raagGroupGen Γ v ∈ Subgroup.centralizer {raagGroupGen Γ v} :=
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ rfl
  refine congrArg Subtype.val ((servatiusCentralizerEquiv Γ v).injective (a₂ :=
    ⟨raagGroupGen Γ v, hm⟩) ?_)
  rw [MulEquiv.apply_symm_apply]
  simp only [servatiusCentralizerEquiv, MulEquiv.trans_apply]
  rw [sg_gen _ ⟨v, Set.mem_insert v _⟩ hm]
  apply (GraphProduct.closedStarEquivProd Γ (fun _ ↦ Multiplicative ℤ) v).symm.injective
  simp only [MulEquiv.symm_apply_apply, GraphProduct.closedStarEquivProd_symm_apply, map_one,
    mul_one, raagGroupGen_def]

/-- `(servatiusCentralizerEquiv Γ v).symm (1, raagGroupGen _ u)` equals `raagGroupGen Γ u.1` in
the ambient group. -/
@[simp] theorem servatiusCentralizerEquiv_symm_one_raagGen (Γ : SimpleGraph V) (v : V)
    (u : Γ.neighborSet v) :
    ((servatiusCentralizerEquiv Γ v).symm (1, raagGroupGen (Γ.induce (Γ.neighborSet v)) u)).1 =
      raagGroupGen Γ u.1 := by
  have hm : raagGroupGen Γ u.1 ∈ Subgroup.centralizer {raagGroupGen Γ v} :=
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ (commute_raagGroupGen_of_adj u.2).eq
  refine congrArg Subtype.val ((servatiusCentralizerEquiv Γ v).injective (a₂ :=
    ⟨raagGroupGen Γ u.1, hm⟩) ?_)
  rw [MulEquiv.apply_symm_apply]
  simp only [servatiusCentralizerEquiv, MulEquiv.trans_apply]
  rw [sg_gen _ ⟨u.1, Set.mem_insert_of_mem v u.2⟩ hm]
  apply (GraphProduct.closedStarEquivProd Γ (fun _ ↦ Multiplicative ℤ) v).symm.injective
  simp only [MulEquiv.symm_apply_apply, GraphProduct.closedStarEquivProd_symm_apply, map_one,
    one_mul, raagGroupGen_def, GraphProduct.induceHomOfSubset_of]

/-- **Servatius Center Theorem**: `Subgroup.center (RightAngledArtinGroup Γ)` equals the parabolic
subgroup on `Γ.universalVerts`. -/
theorem servatius_center_eq_range (Γ : SimpleGraph V) :
    Subgroup.center (RightAngledArtinGroup Γ) =
      (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) Γ.universalVerts).range := by
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_range]
  have hmem : (∃ x, GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ)
      Γ.universalVerts x = g) ↔
      (GraphProduct.support g : Set V) ⊆ Γ.universalVerts :=
    (GraphProduct.mem_parabolicSubgroup_def (G := fun _ ↦ Multiplicative ℤ)).symm.trans
      GraphProduct.mem_parabolicSubgroup_iff_support_subset
  rw [hmem]
  refine ⟨fun hc u hu v huv ↦ by_contra fun hn ↦ raag_not_mem_support_of_commute_gen huv hn
    (hc _) hu, fun hs x ↦ ?_⟩
  classical
  obtain ⟨y, rfl⟩ := GraphProduct.mem_parabolicSubgroup_def.mp
    (GraphProduct.mem_parabolicSubgroup_iff_support_subset.mpr hs)
  refine Commute.eq ?_
  induction x using GraphProduct.induction_on with
  | one => exact .one_left _
  | of v k =>
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective k
    rw [raagGroupGen_zpow]
    exact (comm_induce (fun w ↦ if hvw : v = w.1 then hvw ▸ .refl _ else
      commute_raagGroupGen_of_adj (w.2 (Ne.symm hvw)).symm) y).zpow_left n
  | mul _ _ h₁ h₂ => exact h₁.mul_left h₂

/-- Canonical isomorphism `Subgroup.center (RightAngledArtinGroup Γ) ≃* Multiplicative
(Γ.universalVerts →₀ ℤ)`. -/
def servatiusCenterEquiv (Γ : SimpleGraph V) :
    Subgroup.center (RightAngledArtinGroup Γ) ≃* Multiplicative (Γ.universalVerts →₀ ℤ) :=
  let D := Γ.universalVerts
  let gIso : Γ.induce D ≃g (⊤ : SimpleGraph D) :=
    ⟨Equiv.refl D, fun {a b} ↦
      ⟨fun h ↦ a.2 (fun e ↦ h (Subtype.ext e)), fun h e ↦ h.ne (by dsimp at e; exact e)⟩⟩
  (MulEquiv.subgroupCongr (servatius_center_eq_range Γ)).trans
    ((MonoidHom.ofInjective (GraphProduct.induceHom_injective Γ _ D)).symm.trans
      ((raagMapEquiv gIso).trans (raagCompleteEquivFinsupp D)))

/-- `(servatiusCenterEquiv Γ).symm (.ofAdd (Finsupp.single v 1))` equals `raagGroupGen Γ v.1` in
`RightAngledArtinGroup Γ`. -/
@[simp] theorem servatiusCenterEquiv_symm_single (Γ : SimpleGraph V) (v : Γ.universalVerts) :
    ((servatiusCenterEquiv Γ).symm (.ofAdd (Finsupp.single v 1))).1 = raagGroupGen Γ v.1 := by
  have hm : raagGroupGen Γ v.1 ∈ Subgroup.center (RightAngledArtinGroup Γ) :=
    servatius_center_eq_range Γ ▸ ⟨raagGroupGen (Γ.induce Γ.universalVerts) v, by
      rw [raagGroupGen_def, raagGroupGen_def,
        GraphProduct.induceHom_of (G := fun _ ↦ Multiplicative ℤ)]⟩
  refine congrArg Subtype.val ((servatiusCenterEquiv Γ).injective (a₂ :=
    ⟨raagGroupGen Γ v.1, hm⟩) ?_)
  rw [MulEquiv.apply_symm_apply]
  simp [servatiusCenterEquiv, sg_gen _ v hm]

private def domJoinIso (Γ : SimpleGraph V) :
    Γ ≃g (⊤ : SimpleGraph Γ.universalVerts).join (Γ.induce (Γ.universalVertsᶜ : Set V)) where
  toEquiv := by
    classical
    exact ⟨fun v ↦ if hv : v ∈ Γ.universalVerts then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩,
      Sum.elim Subtype.val Subtype.val,
      fun v ↦ by by_cases h : v ∈ Γ.universalVerts <;> simp [h],
      fun | .inl u => by simp [u.2] | .inr w => by simp [show w.1 ∉ Γ.universalVerts from w.2]⟩
  map_rel_iff' {a b} := by
    classical
    change ((⊤ : SimpleGraph Γ.universalVerts).join _).Adj
      (if ha : _ then _ else _) (if hb : _ then _ else _) ↔ _
    by_cases ha : a ∈ Γ.universalVerts <;> by_cases hb : b ∈ Γ.universalVerts <;>
      simp only [ha, hb, ↓reduceDIte, SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
        SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl, SimpleGraph.induce_adj,
        true_iff, iff_self]
    exacts [⟨fun h ↦ ha (fun e ↦ h (Subtype.ext e)), fun h e ↦ h.ne (congrArg Subtype.val e)⟩,
      ha (by rintro rfl; exact hb ha), (hb (by rintro rfl; exact ha hb)).symm]

/-- **Servatius Join Decomposition**: `RightAngledArtinGroup Γ` splits as the direct product of
its center `Multiplicative (Γ.universalVerts →₀ ℤ)` and the centerless factor
`RightAngledArtinGroup (Γ.induce (Γ.universalVertsᶜ : Set V))`. -/
def servatiusDominatingJoinIso (Γ : SimpleGraph V) :
    RightAngledArtinGroup Γ ≃*
      Multiplicative (Γ.universalVerts →₀ ℤ) ×
        RightAngledArtinGroup (Γ.induce (Γ.universalVertsᶜ : Set V)) :=
  (raagMapEquiv (domJoinIso Γ)).trans
    ((raagJoinEquivProd _ _).trans
      (MulEquiv.prodCongr (raagCompleteEquivFinsupp _) (.refl _)))

/-- Evaluation of `servatiusDominatingJoinIso Γ` on a central generator `v : Γ.universalVerts`. -/
@[simp] theorem servatiusDominatingJoinIso_raagGen_of_mem (Γ : SimpleGraph V)
    (v : Γ.universalVerts) :
    servatiusDominatingJoinIso Γ (raagGroupGen Γ v.1) = (.ofAdd (Finsupp.single v 1), 1) := by
  classical
  simp only [servatiusDominatingJoinIso, MulEquiv.trans_apply, raagMapEquiv_gen]
  rw [show domJoinIso Γ v.1 = .inl v by dsimp [domJoinIso]; simp [v.2],
    raagJoinEquivProd_gen_inl]
  exact Prod.ext (raagCompleteEquivFinsupp_gen v) rfl

/-- Evaluation of `servatiusDominatingJoinIso Γ` on a non-universal generator
`w : (Γ.universalVertsᶜ : Set V)`. -/
@[simp] theorem servatiusDominatingJoinIso_raagGen_of_notMem (Γ : SimpleGraph V)
    (w : (Γ.universalVertsᶜ : Set V)) :
    servatiusDominatingJoinIso Γ (raagGroupGen Γ w.1) =
      (1, raagGroupGen (Γ.induce (Γ.universalVertsᶜ : Set V)) w) := by
  classical
  simp only [servatiusDominatingJoinIso, MulEquiv.trans_apply, raagMapEquiv_gen]
  rw [show domJoinIso Γ w.1 = .inr w by
      dsimp [domJoinIso]; simp [show w.1 ∉ Γ.universalVerts from w.2],
    raagJoinEquivProd_gen_inr]
  exact Prod.ext (map_one (raagCompleteEquivFinsupp _)) rfl

/-- The center of `RightAngledArtinGroup Γ` is trivial if and only if `Γ.universalVerts = ∅`. -/
theorem servatius_center_eq_bot_iff (Γ : SimpleGraph V) :
    Subgroup.center (RightAngledArtinGroup Γ) = ⊥ ↔ Γ.universalVerts = ∅ := by
  refine ⟨fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, fun hemp ↦ ?_⟩
  · have hm : raagGroupGen Γ v ∈ Subgroup.center (RightAngledArtinGroup Γ) :=
      servatius_center_eq_range Γ ▸ ⟨raagGroupGen (Γ.induce Γ.universalVerts) ⟨v, hv⟩, by
        rw [raagGroupGen_def, raagGroupGen_def,
          GraphProduct.induceHom_of (G := fun _ ↦ Multiplicative ℤ)]⟩
    rw [hbot, Subgroup.mem_bot] at hm
    simpa using congrArg (fun x : Multiplicative (V →₀ ℤ) ↦ Multiplicative.toAdd x v)
      (congrArg (raagToFinsuppInt Γ) hm)
  · rw [servatius_center_eq_range, Subgroup.eq_bot_iff_forall]
    rintro _ ⟨y, rfl⟩
    induction y using GraphProduct.induction_on with
    | one => simp
    | of v _ => exact False.elim (hemp ▸ v.2 : v.1 ∈ (∅ : Set V))
    | mul _ _ a b => simp [a, b]

/-- **Servatius Centralizer, Center, and Join Decomposition Theorem**: combines generator
centralizers, center identification, center triviality criterion, and the direct-product join
splitting along `Γ.universalVerts`. -/
theorem servatiusCentralizer_joinDecomposition_raag (Γ : SimpleGraph V) :
    (∀ v : V, Subgroup.centralizer {raagGroupGen Γ v} =
      (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ)
        (insert v (Γ.neighborSet v))).range) ∧
    (∀ v : V, ∃ e : Subgroup.centralizer {raagGroupGen Γ v} ≃*
        Multiplicative ℤ × RightAngledArtinGroup (Γ.induce (Γ.neighborSet v)),
      (e.symm (.ofAdd 1, 1)).1 = raagGroupGen Γ v ∧
      ∀ u : Γ.neighborSet v,
        (e.symm (1, raagGroupGen (Γ.induce (Γ.neighborSet v)) u)).1 = raagGroupGen Γ u.1) ∧
    (Subgroup.center (RightAngledArtinGroup Γ) =
        (GraphProduct.induceHom Γ (fun _ ↦ Multiplicative ℤ) Γ.universalVerts).range ∧
      ∃ e : Subgroup.center (RightAngledArtinGroup Γ) ≃*
          Multiplicative (Γ.universalVerts →₀ ℤ),
        ∀ v : Γ.universalVerts,
          (e.symm (.ofAdd (Finsupp.single v 1))).1 = raagGroupGen Γ v.1) ∧
    (∃ e : RightAngledArtinGroup Γ ≃*
        Multiplicative (Γ.universalVerts →₀ ℤ) ×
          RightAngledArtinGroup (Γ.induce (Γ.universalVertsᶜ : Set V)),
      (∀ v : Γ.universalVerts, e (raagGroupGen Γ v.1) = (.ofAdd (Finsupp.single v 1), 1)) ∧
      (∀ w : (Γ.universalVertsᶜ : Set V),
        e (raagGroupGen Γ w.1) = (1, raagGroupGen (Γ.induce (Γ.universalVertsᶜ : Set V)) w))) ∧
    (Subgroup.center (RightAngledArtinGroup Γ) = ⊥ ↔ Γ.universalVerts = ∅) :=
  ⟨servatius_centralizer_raagGen Γ,
   fun v ↦ ⟨servatiusCentralizerEquiv Γ v,
     servatiusCentralizerEquiv_symm_ofAdd_one_one Γ v,
     servatiusCentralizerEquiv_symm_one_raagGen Γ v⟩,
   ⟨servatius_center_eq_range Γ, servatiusCenterEquiv Γ, servatiusCenterEquiv_symm_single Γ⟩,
   ⟨servatiusDominatingJoinIso Γ,
     servatiusDominatingJoinIso_raagGen_of_mem Γ,
     servatiusDominatingJoinIso_raagGen_of_notMem Γ⟩,
   servatius_center_eq_bot_iff Γ⟩

/-! ### 5. Concrete Non-Vacuity Witnesses -/

-- Non-vacuity witnesses on `⊥` (`F₂`), `⊤` (`ℤ²`), and `SimpleGraph.starGraph 0` (`ℤ × F₂`).
example :
    (salvettiEulerChar (⊥ : SimpleGraph (Fin 2)) = -1 ∧
      Subgroup.center (RightAngledArtinGroup (⊥ : SimpleGraph (Fin 2))) = ⊥) ∧
    (salvettiEulerChar (⊤ : SimpleGraph (Fin 2)) = 0 ∧
      (⊤ : SimpleGraph (Fin 2)).universalVerts = Set.univ) ∧
    ((0 : Fin 3) ∈ (SimpleGraph.starGraph (0 : Fin 3)).universalVerts ∧
      (1 : Fin 3) ∉ (SimpleGraph.starGraph (0 : Fin 3)).universalVerts ∧
      Subgroup.center (RightAngledArtinGroup (SimpleGraph.starGraph (0 : Fin 3))) ≠ ⊥) := by
  refine ⟨⟨by rw [salvettiEulerChar_bot]; norm_num,
    (servatius_center_eq_bot_iff _).mpr <|
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        simpa using hv (by fin_cases v <;> decide : v ≠ 1 - v)⟩,
    ⟨by rw [salvettiEulerChar_top]; simp,
      Set.eq_univ_iff_forall.mpr fun _ _ h ↦ h⟩,
    ⟨SimpleGraph.isUniversal_starGraph_self,
      fun h1 ↦ by simpa using h1 (by decide : (1 : Fin 3) ≠ 2),
      fun hb ↦ Set.eq_empty_iff_forall_notMem.mp
        ((servatius_center_eq_bot_iff _).mp hb) 0 SimpleGraph.isUniversal_starGraph_self⟩⟩

end PaperLib.GroupTheory.Artin

end
