module

public import PaperLib.Combinatorics.Digraph.TensorProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Farey Directed Graphs over Commutative Rings

This module develops the theory of unimodular (coprime) vertex pairs `FareyVertex R` and Farey
directed graphs `fareyDigraph R` over arbitrary commutative rings `R`:

1. **Unimodular vertices and group actions (`FareyVertex`)**:
   unimodular pairs `(x, y) ∈ R × R` satisfying `IsCoprime x y`, with extensionality
   (`FareyVertex.ext`), standard basis vertices `FareyVertex.e1` and `FareyVertex.e2`, negation,
   the free unit scaling action of `Rˣ` (`FareyVertex.instMulActionUnits`), and the left linear
   action of `SL(2, R)` (`FareyVertex.instMulActionSL2`) commuting with unit scaling and negation.
2. **Projective equivalence (`FareyVertex.EquivVertex`)**:
   the `Rˣ`-orbit equivalence relation `∃ lam : Rˣ, lam • u = v`, its `Setoid` instance,
   characterization of the equivalence classes of `e1` and `e2`, and `SL(2, R)`-equivariance.
3. **The Farey directed graph (`fareyDigraph`)**:
   adjacency `(fareyDigraph R).Adj u v ↔ u.fst * v.snd - u.snd * v.fst = 1`, exact
   characterizations of looplessness (`Nontrivial R`), asymmetry (`(2 : R) ≠ 0`), and symmetry
   (`(2 : R) = 0`), edge-reversal via negation, basis adjacency criteria, `SL(2, R)`
   automorphisms `fareyDigraph.sl2Iso`, simple transitivity on directed edges
   (`fareyDigraph.existsUnique_sl2_smul_e1_e2` and `fareyDigraph.existsUnique_sl2_smul_edge_eq`),
   and vertex transitivity (`fareyDigraph.exists_sl2_smul_eq`).
4. **Ring-homomorphism functoriality, ring products, and `ZMod n` decompositions**:
   pushforward `FareyVertex.map` and `fareyDigraph.mapHom` equivariant for `SL(2, R)`, ring
   isomorphism transport `fareyDigraphRingEquivIso`, product-to-tensor isomorphism
   `fareyDigraphProdIso : fareyDigraph (R × S) ≃ (fareyDigraph R).tensorProd (fareyDigraph S)`,
   the GCD criterion `isCoprime_zmod_iff_gcd`, Chinese remainder isomorphism
   `fareyDigraphZModMulIso`, surjectivity of modular reduction
   `FareyVertex.map_zmod_castHom_surjective` (including prime-power reductions), indexed walk
   transport, and concrete witnesses on `ZMod 2`, `ZMod 3`, `ZMod 4`, and `ZMod 6`.

## Main declarations

- `PaperLib.FareyVertex`, `PaperLib.FareyVertex.mk`, `PaperLib.FareyVertex.fst`,
  `PaperLib.FareyVertex.snd`, `PaperLib.FareyVertex.coprime`,
  `PaperLib.FareyVertex.ext`, `PaperLib.FareyVertex.e1`, `PaperLib.FareyVertex.e2`,
  `PaperLib.FareyVertex.neg_eq_self_iff`, `PaperLib.FareyVertex.units_smul_eq_self_iff`,
  `PaperLib.FareyVertex.sl2_smul_comm_unit`, `PaperLib.FareyVertex.sl2_smul_neg`
- `PaperLib.FareyVertex.EquivVertex`, `PaperLib.FareyVertex.equivVertex_iff`,
  `PaperLib.FareyVertex.equivVertex_e1_iff`, `PaperLib.FareyVertex.equivVertex_e2_iff`,
  `PaperLib.FareyVertex.equivVertex_sl2_smul_iff`
- `PaperLib.fareyDigraph`, `PaperLib.fareyDigraph_adj`,
  `PaperLib.fareyDigraph.e1_adj_e2`, `PaperLib.fareyDigraph.isLoopless_iff_nontrivial`,
  `PaperLib.fareyDigraph.isOriented_iff_two_ne_zero`,
  `PaperLib.fareyDigraph.isSymmetric_iff_two_eq_zero`,
  `PaperLib.fareyDigraph.sl2Iso`, `PaperLib.fareyDigraph.existsUnique_sl2_smul_e1_e2`,
  `PaperLib.fareyDigraph.existsUnique_sl2_smul_edge_eq`,
  `PaperLib.fareyDigraph.exists_sl2_smul_eq`
- `PaperLib.FareyVertex.map`, `PaperLib.fareyDigraph.mapHom`,
  `PaperLib.fareyDigraphRingEquivIso`, `PaperLib.fareyVertexProdEquiv`,
  `PaperLib.fareyDigraphProdIso`
- `PaperLib.isCoprime_zmod_iff_gcd`, `PaperLib.fareyDigraphZModMulIso`,
  `PaperLib.card_fareyVertex_zmod_mul`, `PaperLib.card_finWalk_fareyDigraph_zmod_mul`,
  `PaperLib.FareyVertex.map_intCast_zmod_surjective`,
  `PaperLib.FareyVertex.map_zmod_castHom_surjective`,
  `PaperLib.FareyVertex.map_zmod_pow_surjective`
- `PaperLib.fareyDigraph.mapFinWalk`, `PaperLib.fareyDigraph.smulFinWalk`,
  `PaperLib.fareyDigraph.sixCycleWalk`

## References

* Ian Short, Matty van Son, and Andrei Zabolotskii, *Frieze patterns and Farey complexes*,
  Advances in Mathematics (2025), 110269, `doi:10.1016/j.aim.2025.110269`.
* Michael Cuntz and Thorsten Holm, *Frieze patterns over integers and other subsets of the complex
  numbers*, Journal of Combinatorial Algebra (2019), `doi:10.4171/jca/29`.
* John H. Conway and Harold S. M. Coxeter, *Triangulated polygons and frieze patterns*, The
  Mathematical Gazette (1973), `doi:10.2307/3615561`.
* Harold S. M. Coxeter, *Frieze patterns*, Acta Arithmetica 18 (1971), 297–310,
  `doi:10.4064/aa-18-1-297-310`.
* John H. Conway and Richard K. Guy, *The Book of Numbers*, Springer (1996),
  `doi:10.1007/978-1-4612-4072-3`.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer (1998),
  `doi:10.1007/978-1-4612-0619-4`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace PaperLib

/-- A vertex of the Farey directed graph over a commutative ring `R`: a unimodular pair
`(x, y) ∈ R × R` satisfying `IsCoprime x y`. -/
@[ext]
structure FareyVertex (R : Type*) [CommRing R] where
  /-- The first coordinate of a Farey vertex. -/
  fst : R
  /-- The second coordinate of a Farey vertex. -/
  snd : R
  /-- The unimodularity (coprimality) witness of a Farey vertex. -/
  coprime : IsCoprime fst snd

namespace FareyVertex

section BasicAPI

variable {R : Type*} [CommRing R]

/-- View a Farey vertex as an underlying pair in `R × R`. -/
@[expose] def toProd (v : FareyVertex R) : R × R :=
  (v.fst, v.snd)

lemma toProd_def (v : FareyVertex R) : v.toProd = (v.fst, v.snd) := rfl

@[simp]
theorem fst_mk (x y : R) (h : IsCoprime x y) : (mk x y h).fst = x := rfl

@[simp]
theorem snd_mk (x y : R) (h : IsCoprime x y) : (mk x y h).snd = y := rfl

@[simp, grind =]
theorem toProd_fst (v : FareyVertex R) : v.toProd.1 = v.fst := rfl

@[simp, grind =]
theorem toProd_snd (v : FareyVertex R) : v.toProd.2 = v.snd := rfl

@[simp]
theorem mk_fst_snd (v : FareyVertex R) (h : IsCoprime v.fst v.snd := v.coprime) :
    mk v.fst v.snd h = v :=
  rfl

theorem toProd_injective : Function.Injective (toProd (R := R)) :=
  fun _ _ h ↦ FareyVertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance instDecidableEq [DecidableEq R] : DecidableEq (FareyVertex R) :=
  fun u v ↦ decidable_of_iff (u.fst = v.fst ∧ u.snd = v.snd) FareyVertex.ext_iff.symm

instance instFinite [Finite R] : Finite (FareyVertex R) :=
  Finite.of_injective toProd toProd_injective

noncomputable instance instFintype [Fintype R] : Fintype (FareyVertex R) :=
  Fintype.ofFinite _

/-- The first standard basis vertex `(1, 0) : FareyVertex R`. -/
@[expose] def e1 : FareyVertex R :=
  mk 1 0 isCoprime_one_left

/-- The second standard basis vertex `(0, 1) : FareyVertex R`. -/
@[expose] def e2 : FareyVertex R :=
  mk 0 1 isCoprime_one_right

@[simp, grind =]
theorem e1_fst : (e1 : FareyVertex R).fst = 1 := rfl

@[simp, grind =]
theorem e1_snd : (e1 : FareyVertex R).snd = 0 := rfl

@[simp, grind =]
theorem e2_fst : (e2 : FareyVertex R).fst = 0 := rfl

@[simp, grind =]
theorem e2_snd : (e2 : FareyVertex R).snd = 1 := rfl

instance instInhabited : Inhabited (FareyVertex R) :=
  ⟨e1⟩

theorem e1_ne_e2 [Nontrivial R] : (e1 : FareyVertex R) ≠ e2 := by
  intro h
  have h1 : (1 : R) = 0 := congrArg fst h
  exact one_ne_zero h1

theorem ne_zero_or_ne_zero [Nontrivial R] (v : FareyVertex R) : v.fst ≠ 0 ∨ v.snd ≠ 0 :=
  v.coprime.ne_zero_or_ne_zero

end BasicAPI

section NegAndActions

variable {R : Type*} [CommRing R]

instance instNeg : Neg (FareyVertex R) where
  neg v := mk (-v.fst) (-v.snd) v.coprime.neg_neg

@[simp, grind =]
theorem neg_fst (v : FareyVertex R) : (-v).fst = -v.fst := rfl

@[simp, grind =]
theorem neg_snd (v : FareyVertex R) : (-v).snd = -v.snd := rfl

instance instInvolutiveNeg : InvolutiveNeg (FareyVertex R) where
  neg_neg v := by ext <;> simp

/-- A Farey vertex equals its own negation if and only if `2 = 0` in `R`. -/
theorem neg_eq_self_iff (v : FareyVertex R) : -v = v ↔ (2 : R) = 0 := by
  constructor
  · intro h
    have h1 : -v.fst = v.fst := congrArg fst h
    have h2 : -v.snd = v.snd := congrArg snd h
    have h2x : (2 : R) * v.fst = 0 := by linear_combination -h1
    have h2y : (2 : R) * v.snd = 0 := by linear_combination -h2
    obtain ⟨a, b, hab⟩ := v.coprime
    calc
      (2 : R) = (2 : R) * 1 := (mul_one _).symm
      _ = (2 : R) * (a * v.fst + b * v.snd) := by rw [hab]
      _ = a * ((2 : R) * v.fst) + b * ((2 : R) * v.snd) := by ring
      _ = 0 := by rw [h2x, h2y, mul_zero, mul_zero, add_zero]
  · intro h2
    ext
    · have h0 : v.fst + v.fst = (2 : R) * v.fst := (two_mul v.fst).symm
      rw [h2, zero_mul] at h0
      exact neg_eq_iff_add_eq_zero.mpr h0
    · have h0 : v.snd + v.snd = (2 : R) * v.snd := (two_mul v.snd).symm
      rw [h2, zero_mul] at h0
      exact neg_eq_iff_add_eq_zero.mpr h0

instance instSMulUnits : SMul Rˣ (FareyVertex R) where
  smul lam v :=
    mk ((lam : R) * v.fst) ((lam : R) * v.snd)
      ((isCoprime_mul_unit_left lam.isUnit v.fst v.snd).mpr v.coprime)

@[simp, grind =]
theorem units_smul_fst (lam : Rˣ) (v : FareyVertex R) : (lam • v).fst = (lam : R) * v.fst := rfl

@[simp, grind =]
theorem units_smul_snd (lam : Rˣ) (v : FareyVertex R) : (lam • v).snd = (lam : R) * v.snd := rfl

instance instMulActionUnits : MulAction Rˣ (FareyVertex R) where
  one_smul v := by ext <;> simp
  mul_smul u w v := by ext <;> simp [mul_assoc]

@[simp]
theorem neg_one_smul (v : FareyVertex R) : (-1 : Rˣ) • v = -v := by
  ext <;> simp

/-- The `Rˣ` scaling action on `FareyVertex R` is free over any commutative ring `R`. -/
@[simp]
theorem units_smul_eq_self_iff {lam : Rˣ} {v : FareyVertex R} : lam • v = v ↔ lam = 1 := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ by rw [h, one_smul]⟩
  have h1 : (lam : R) * v.fst = v.fst := congrArg fst h
  have h2 : (lam : R) * v.snd = v.snd := congrArg snd h
  obtain ⟨a, b, hab⟩ := v.coprime
  calc
    (lam : R) = (lam : R) * 1 := (mul_one _).symm
    _ = (lam : R) * (a * v.fst + b * v.snd) := by rw [hab]
    _ = a * ((lam : R) * v.fst) + b * ((lam : R) * v.snd) := by ring
    _ = a * v.fst + b * v.snd := by rw [h1, h2]
    _ = 1 := hab

theorem units_smul_injective (v : FareyVertex R) :
    Function.Injective (· • v : Rˣ → FareyVertex R) := by
  intro u w huw
  dsimp only at huw
  have h : (w⁻¹ * u) • v = v := by rw [mul_smul, huw, inv_smul_smul]
  exact (inv_mul_eq_one.mp (units_smul_eq_self_iff.mp h)).symm

@[simp]
theorem units_smul_eq_iff {u w : Rˣ} {v : FareyVertex R} : u • v = w • v ↔ u = w :=
  (units_smul_injective v).eq_iff

/-- Left multiplication of column vectors by matrices in `SL(2, R)` acts on `FareyVertex R`. -/
instance instSMulSL2 : SMul (SL(2, R)) (FareyVertex R) where
  smul A v :=
    mk (A 0 0 * v.fst + A 0 1 * v.snd) (A 1 0 * v.fst + A 1 1 * v.snd) (by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        v.coprime.mulVecSL (v := ![v.fst, v.snd]) A)

@[simp, grind =]
theorem sl2_smul_fst (A : SL(2, R)) (v : FareyVertex R) :
    (A • v).fst = A 0 0 * v.fst + A 0 1 * v.snd := rfl

@[simp, grind =]
theorem sl2_smul_snd (A : SL(2, R)) (v : FareyVertex R) :
    (A • v).snd = A 1 0 * v.fst + A 1 1 * v.snd := rfl

theorem toVec_sl2_smul (A : SL(2, R)) (v : FareyVertex R) :
    ![(A • v).fst, (A • v).snd] = A.1 *ᵥ ![v.fst, v.snd] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

instance instMulActionSL2 : MulAction (SL(2, R)) (FareyVertex R) where
  one_smul v := by ext <;> simp
  mul_smul A B v := by
    ext
    · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem sl2_smul_comm_unit (A : SL(2, R)) (lam : Rˣ) (v : FareyVertex R) :
    A • (lam • v) = lam • (A • v) := by
  ext <;> simp <;> ring

instance instSMulCommClassSL2Units : SMulCommClass (SL(2, R)) Rˣ (FareyVertex R) where
  smul_comm := sl2_smul_comm_unit

instance instSMulCommClassUnitsSL2 : SMulCommClass Rˣ (SL(2, R)) (FareyVertex R) where
  smul_comm lam A v := (sl2_smul_comm_unit A lam v).symm

@[simp]
theorem sl2_smul_neg (A : SL(2, R)) (v : FareyVertex R) : A • (-v) = -(A • v) := by
  ext <;> simp <;> ring

@[grind =]
theorem sl2_smul_e1_fst (A : SL(2, R)) : (A • (e1 : FareyVertex R)).fst = A 0 0 := by simp

@[grind =]
theorem sl2_smul_e1_snd (A : SL(2, R)) : (A • (e1 : FareyVertex R)).snd = A 1 0 := by simp

@[grind =]
theorem sl2_smul_e2_fst (A : SL(2, R)) : (A • (e2 : FareyVertex R)).fst = A 0 1 := by simp

@[grind =]
theorem sl2_smul_e2_snd (A : SL(2, R)) : (A • (e2 : FareyVertex R)).snd = A 1 1 := by simp

end NegAndActions

section EquivVertex

variable {R : Type*} [CommRing R]

/-- Projective equivalence on `FareyVertex R`: `u` and `v` lie in the same `Rˣ`-orbit. -/
@[expose] def EquivVertex (u v : FareyVertex R) : Prop :=
  ∃ lam : Rˣ, lam • u = v

lemma equivVertex_def (u v : FareyVertex R) :
    EquivVertex u v = ∃ lam : Rˣ, lam • u = v := rfl

@[grind =]
theorem equivVertex_iff (u v : FareyVertex R) :
    EquivVertex u v ↔ ∃ lam : Rˣ, lam • u = v := .rfl

@[refl]
theorem equivVertex_refl (v : FareyVertex R) : EquivVertex v v :=
  ⟨1, one_smul _ _⟩

@[symm]
theorem equivVertex_symm {u v : FareyVertex R} (h : EquivVertex u v) : EquivVertex v u := by
  obtain ⟨lam, rfl⟩ := h
  exact ⟨lam⁻¹, inv_smul_smul lam u⟩

@[trans]
theorem equivVertex_trans {u v w : FareyVertex R} (h1 : EquivVertex u v) (h2 : EquivVertex v w) :
    EquivVertex u w := by
  obtain ⟨lam1, rfl⟩ := h1
  obtain ⟨lam2, rfl⟩ := h2
  exact ⟨lam2 * lam1, mul_smul lam2 lam1 u⟩

theorem equivVertex_equivalence : Equivalence (EquivVertex (R := R)) where
  refl := equivVertex_refl
  symm := equivVertex_symm
  trans := equivVertex_trans

instance instSetoid : Setoid (FareyVertex R) where
  r := EquivVertex
  iseqv := equivVertex_equivalence

@[simp]
theorem setoid_iff (u v : FareyVertex R) : u ≈ v ↔ EquivVertex u v := .rfl

@[simp]
theorem equivVertex_self (v : FareyVertex R) : EquivVertex v v :=
  equivVertex_refl v

theorem equivVertex_neg_self (v : FareyVertex R) : EquivVertex v (-v) :=
  ⟨-1, neg_one_smul v⟩

@[simp]
theorem equivVertex_neg_left_iff (u v : FareyVertex R) :
    EquivVertex (-u) v ↔ EquivVertex u v :=
  ⟨fun h ↦ equivVertex_trans (equivVertex_neg_self u) h,
    fun h ↦ equivVertex_trans (equivVertex_symm (equivVertex_neg_self u)) h⟩

@[simp]
theorem equivVertex_neg_right_iff (u v : FareyVertex R) :
    EquivVertex u (-v) ↔ EquivVertex u v :=
  ⟨fun h ↦ equivVertex_trans h (equivVertex_symm (equivVertex_neg_self v)),
    fun h ↦ equivVertex_trans h (equivVertex_neg_self v)⟩

/-- Characterization of vertices projectively equivalent to `e1`. -/
theorem equivVertex_e1_iff (v : FareyVertex R) :
    EquivVertex (e1 : FareyVertex R) v ↔ v.snd = 0 ∧ IsUnit v.fst := by
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨h0, ⟨lam, hlam⟩⟩
    refine ⟨lam, ?_⟩
    ext <;> simp [hlam, h0]

/-- Characterization of vertices projectively equivalent to `e2`. -/
theorem equivVertex_e2_iff (v : FareyVertex R) :
    EquivVertex (e2 : FareyVertex R) v ↔ v.fst = 0 ∧ IsUnit v.snd := by
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨h0, ⟨lam, hlam⟩⟩
    refine ⟨lam, ?_⟩
    ext <;> simp [hlam, h0]

@[simp]
theorem equivVertex_sl2_smul_iff (A : SL(2, R)) (u v : FareyVertex R) :
    EquivVertex (A • u) (A • v) ↔ EquivVertex u v := by
  constructor
  · rintro ⟨lam, h⟩
    refine ⟨lam, ?_⟩
    have h1 := congrArg (A⁻¹ • ·) h
    simpa [sl2_smul_comm_unit] using h1
  · rintro ⟨lam, rfl⟩
    exact ⟨lam, (sl2_smul_comm_unit A lam u).symm⟩

end EquivVertex

end FareyVertex

/-! ### The Farey Directed Graph -/

/-- The Farey directed graph over a commutative ring `R`, whose vertices are unimodular pairs
`FareyVertex R` and where a directed arc `u → v` exists whenever `det [u, v] = 1`, i.e.,
`u.fst * v.snd - u.snd * v.fst = 1`. -/
@[expose] def fareyDigraph (R : Type*) [CommRing R] : Digraph (FareyVertex R) where
  Adj u v := u.fst * v.snd - u.snd * v.fst = 1

lemma fareyDigraph_def (R : Type*) [CommRing R] :
    fareyDigraph R = ⟨fun u v ↦ u.fst * v.snd - u.snd * v.fst = 1⟩ := rfl

@[simp, grind =]
theorem fareyDigraph_adj {R : Type*} [CommRing R] (u v : FareyVertex R) :
    (fareyDigraph R).Adj u v ↔ u.fst * v.snd - u.snd * v.fst = 1 := .rfl

namespace fareyDigraph

section AdjacencyAndSymmetry

variable {R : Type*} [CommRing R]

theorem e1_adj_e2 : (fareyDigraph R).Adj FareyVertex.e1 FareyVertex.e2 := by
  simp

theorem adj_iff_det_eq_one (u v : FareyVertex R) :
    (fareyDigraph R).Adj u v ↔
      (!![u.fst, v.fst; u.snd, v.snd] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rw [fareyDigraph_adj, Matrix.det_fin_two_of, mul_comm u.snd v.fst]

theorem not_adj_self [Nontrivial R] (u : FareyVertex R) : ¬ (fareyDigraph R).Adj u u := by
  rw [fareyDigraph_adj]
  have h0 : u.fst * u.snd - u.snd * u.fst = 0 := by ring
  rw [h0]
  exact zero_ne_one

theorem isLoopless_iff_nontrivial : (fareyDigraph R).IsLoopless ↔ Nontrivial R := by
  constructor
  · intro h
    refine ⟨⟨FareyVertex.e1.fst, FareyVertex.e1.snd, ?_⟩⟩
    intro h10
    apply h FareyVertex.e1
    rw [fareyDigraph_adj, FareyVertex.e1_fst, FareyVertex.e1_snd, mul_zero, zero_mul, sub_self]
    exact h10.symm
  · intro h u
    exact not_adj_self u

theorem adj_neg_self_left [Nontrivial R] (u : FareyVertex R) :
    ¬ (fareyDigraph R).Adj (-u) u := by
  rw [fareyDigraph_adj, FareyVertex.neg_fst, FareyVertex.neg_snd]
  have h0 : (-u.fst) * u.snd - (-u.snd) * u.fst = 0 := by ring
  rw [h0]
  exact zero_ne_one

theorem adj_neg_self_right [Nontrivial R] (u : FareyVertex R) :
    ¬ (fareyDigraph R).Adj u (-u) := by
  rw [fareyDigraph_adj, FareyVertex.neg_fst, FareyVertex.neg_snd]
  have h0 : u.fst * (-u.snd) - u.snd * (-u.fst) = 0 := by ring
  rw [h0]
  exact zero_ne_one

theorem adj_neg_left_iff (u v : FareyVertex R) :
    (fareyDigraph R).Adj (-u) v ↔ (fareyDigraph R).Adj v u := by
  simp only [fareyDigraph_adj, FareyVertex.neg_fst, FareyVertex.neg_snd]
  have h : (-u.fst) * v.snd - (-u.snd) * v.fst = v.fst * u.snd - v.snd * u.fst := by ring
  rw [h]

theorem adj_neg_right_iff (u v : FareyVertex R) :
    (fareyDigraph R).Adj u (-v) ↔ (fareyDigraph R).Adj v u := by
  simp only [fareyDigraph_adj, FareyVertex.neg_fst, FareyVertex.neg_snd]
  have h : u.fst * (-v.snd) - u.snd * (-v.fst) = v.fst * u.snd - v.snd * u.fst := by ring
  rw [h]

theorem adj_neg_neg_iff (u v : FareyVertex R) :
    (fareyDigraph R).Adj (-u) (-v) ↔ (fareyDigraph R).Adj u v := by
  rw [adj_neg_left_iff, adj_neg_left_iff]

theorem adj_e1_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj FareyVertex.e1 v ↔ v.snd = 1 := by simp [fareyDigraph_adj]

theorem adj_e2_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj FareyVertex.e2 v ↔ v.fst = -1 := by
  simp [fareyDigraph_adj, neg_eq_iff_eq_neg]

theorem adj_e1_right_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj v FareyVertex.e1 ↔ v.snd = -1 := by
  simp [fareyDigraph_adj, neg_eq_iff_eq_neg]

theorem adj_e2_right_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj v FareyVertex.e2 ↔ v.fst = 1 := by simp [fareyDigraph_adj]

theorem adj_neg_e1_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj v (-FareyVertex.e1) ↔ v.snd = 1 := by
  rw [adj_neg_right_iff, adj_e1_iff]

theorem adj_neg_e1_right_iff (v : FareyVertex R) :
    (fareyDigraph R).Adj (-FareyVertex.e1) v ↔ v.snd = -1 := by
  rw [adj_neg_left_iff, adj_e1_right_iff]

/-- `fareyDigraph R` is oriented (asymmetric) if and only if `2 ≠ 0` in `R`. -/
theorem isOriented_iff_two_ne_zero : (fareyDigraph R).IsOriented ↔ (2 : R) ≠ 0 := by
  constructor
  · intro h h2
    apply h (e1_adj_e2 (R := R))
    rw [fareyDigraph_adj, FareyVertex.e2_fst, FareyVertex.e1_snd, FareyVertex.e2_snd,
      FareyVertex.e1_fst]
    linear_combination -h2
  · intro h2 u v huv hvu
    rw [fareyDigraph_adj] at huv hvu
    apply h2
    linear_combination -(huv + hvu)

/-- `fareyDigraph R` is symmetric if and only if `2 = 0` in `R`. -/
theorem isSymmetric_iff_two_eq_zero : (fareyDigraph R).IsSymmetric ↔ (2 : R) = 0 := by
  constructor
  · intro h
    have hrev := h (e1_adj_e2 (R := R))
    rw [fareyDigraph_adj, FareyVertex.e2_fst, FareyVertex.e1_snd, FareyVertex.e2_snd,
      FareyVertex.e1_fst] at hrev
    linear_combination -hrev
  · intro h2 u v huv
    rw [fareyDigraph_adj] at huv ⊢
    linear_combination -h2 - huv

theorem units_smul_adj_iff (lam : Rˣ) (u v : FareyVertex R) :
    (fareyDigraph R).Adj (lam • u) (lam⁻¹ • v) ↔ (fareyDigraph R).Adj u v := by
  simp only [fareyDigraph_adj, FareyVertex.units_smul_fst, FareyVertex.units_smul_snd]
  have h :
      ((lam : R) * u.fst) * (((lam⁻¹ : Rˣ) : R) * v.snd) -
          ((lam : R) * u.snd) * (((lam⁻¹ : Rˣ) : R) * v.fst) =
        ((lam : R) * ((lam⁻¹ : Rˣ) : R)) * (u.fst * v.snd - u.snd * v.fst) := by ring
  rw [h, Units.mul_inv, one_mul]

end AdjacencyAndSymmetry

section SL2Action

variable {R : Type*} [CommRing R]

theorem pairing_sl2_smul (A : SL(2, R)) (u v : FareyVertex R) :
    (A • u).fst * (A • v).snd - (A • u).snd * (A • v).fst =
      u.fst * v.snd - u.snd * v.fst := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two A.1]
    exact A.det_coe
  calc
    (A • u).fst * (A • v).snd - (A • u).snd * (A • v).fst
        = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (u.fst * v.snd - u.snd * v.fst) := by
          simp only [FareyVertex.sl2_smul_fst, FareyVertex.sl2_smul_snd]
          ring
    _ = 1 * (u.fst * v.snd - u.snd * v.fst) := by rw [hdet]
    _ = u.fst * v.snd - u.snd * v.fst := one_mul _

theorem smul_adj_smul_iff (A : SL(2, R)) (u v : FareyVertex R) :
    (fareyDigraph R).Adj (A • u) (A • v) ↔ (fareyDigraph R).Adj u v := by
  rw [fareyDigraph_adj, fareyDigraph_adj, pairing_sl2_smul]

/-- Left action by `A : SL(2, R)` as a digraph automorphism of `fareyDigraph R`. -/
@[expose] def sl2Iso (A : SL(2, R)) : (fareyDigraph R).Iso (fareyDigraph R) where
  toEquiv := MulAction.toPerm A
  map_rel_iff' := smul_adj_smul_iff A _ _

@[simp, grind =]
theorem sl2Iso_apply (A : SL(2, R)) (v : FareyVertex R) : sl2Iso A v = A • v := rfl

@[simp, grind =]
theorem sl2Iso_symm_apply (A : SL(2, R)) (v : FareyVertex R) : (sl2Iso A).symm v = A⁻¹ • v := rfl

@[simp]
theorem sl2Iso_one : sl2Iso (1 : SL(2, R)) = RelIso.refl (fareyDigraph R).Adj := by
  ext v <;> simp

theorem sl2Iso_mul (A B : SL(2, R)) :
    sl2Iso (A * B) = (sl2Iso B).trans (sl2Iso A) := by
  ext v <;> simp [mul_smul]

@[simp]
theorem sl2Iso_symm (A : SL(2, R)) : (sl2Iso A).symm = sl2Iso A⁻¹ := by
  ext v <;> rfl

/-- `SL(2, R)` acts simply transitively on directed edges of `fareyDigraph R`: every directed edge
`(u, v)` is the unique image of `(e1, e2)` under an element of `SL(2, R)`. -/
theorem existsUnique_sl2_smul_e1_e2 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    ∃! A : SL(2, R), A • (FareyVertex.e1 : FareyVertex R) = u ∧ A • FareyVertex.e2 = v := by
  let A : SL(2, R) := ⟨!![u.fst, v.fst; u.snd, v.snd], (adj_iff_det_eq_one u v).mp h⟩
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · ext <;> simp only [FareyVertex.sl2_smul_e1_fst, FareyVertex.sl2_smul_e1_snd] <;> rfl
  · ext <;> simp only [FareyVertex.sl2_smul_e2_fst, FareyVertex.sl2_smul_e2_snd] <;> rfl
  · rintro B ⟨hB1, hB2⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [A] using congrArg FareyVertex.fst hB1
    · simpa [A] using congrArg FareyVertex.fst hB2
    · simpa [A] using congrArg FareyVertex.snd hB1
    · simpa [A] using congrArg FareyVertex.snd hB2

/-- `SL(2, R)` acts simply transitively on all directed edges of `fareyDigraph R`. -/
theorem existsUnique_sl2_smul_edge_eq {u₁ v₁ u₂ v₂ : FareyVertex R}
    (h₁ : (fareyDigraph R).Adj u₁ v₁) (h₂ : (fareyDigraph R).Adj u₂ v₂) :
    ∃! A : SL(2, R), A • u₁ = u₂ ∧ A • v₁ = v₂ := by
  obtain ⟨A₁, ⟨hA₁1, hA₁2⟩, _⟩ := existsUnique_sl2_smul_e1_e2 h₁
  obtain ⟨A₂, ⟨hA₂1, hA₂2⟩, hA₂u⟩ := existsUnique_sl2_smul_e1_e2 h₂
  refine ⟨A₂ * A₁⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [mul_smul, ← hA₁1, inv_smul_smul, hA₂1]
  · rw [mul_smul, ← hA₁2, inv_smul_smul, hA₂2]
  · rintro B ⟨hB1, hB2⟩
    have hBA₁ : (B * A₁) • (FareyVertex.e1 : FareyVertex R) = u₂ ∧
        (B * A₁) • FareyVertex.e2 = v₂ := by
      rw [mul_smul, mul_smul, hA₁1, hA₁2]
      exact ⟨hB1, hB2⟩
    have h_eq : B * A₁ = A₂ := hA₂u (B * A₁) hBA₁
    exact eq_mul_inv_of_mul_eq h_eq

/-- Characterization of the `SL(2, R)`-stabilizer of `e1`. -/
theorem sl2_smul_e1_eq_e1_iff (A : SL(2, R)) :
    A • (FareyVertex.e1 : FareyVertex R) = FareyVertex.e1 ↔
      A 0 0 = 1 ∧ A 1 0 = 0 ∧ A 1 1 = 1 := by
  constructor
  · intro h
    have h00 : A 0 0 = 1 := by simpa using congrArg FareyVertex.fst h
    have h10 : A 1 0 = 0 := by simpa using congrArg FareyVertex.snd h
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two A.1]
      exact A.det_coe
    have h11 : A 1 1 = 1 := by simpa [h00, h10] using hdet
    exact ⟨h00, h10, h11⟩
  · rintro ⟨h00, h10, _⟩
    ext <;> simp [h00, h10]

/-- Every vertex in `fareyDigraph R` has at least one outgoing neighbor. -/
theorem exists_adj_right (u : FareyVertex R) : ∃ v : FareyVertex R, (fareyDigraph R).Adj u v := by
  obtain ⟨a, b, hab⟩ := u.coprime
  have hcop : IsCoprime (-b) a :=
    ⟨-u.snd, u.fst, by linear_combination hab⟩
  refine ⟨FareyVertex.mk (-b) a hcop, ?_⟩
  rw [fareyDigraph_adj, FareyVertex.fst_mk, FareyVertex.snd_mk]
  linear_combination hab

/-- Every vertex in `fareyDigraph R` has at least one incoming neighbor. -/
theorem exists_adj_left (v : FareyVertex R) : ∃ u : FareyVertex R, (fareyDigraph R).Adj u v := by
  obtain ⟨u, hu⟩ := exists_adj_right (-v)
  exact ⟨u, (adj_neg_left_iff v u).mp hu⟩

/-- `SL(2, R)` acts transitively on `FareyVertex R`. -/
theorem exists_sl2_smul_eq (u₁ u₂ : FareyVertex R) : ∃ A : SL(2, R), A • u₁ = u₂ := by
  obtain ⟨v₁, h₁⟩ := exists_adj_right u₁
  obtain ⟨v₂, h₂⟩ := exists_adj_right u₂
  obtain ⟨A, ⟨hA, _⟩, _⟩ := existsUnique_sl2_smul_edge_eq h₁ h₂
  exact ⟨A, hA⟩

end SL2Action

end fareyDigraph

/-! ### Functoriality Along Ring Homomorphisms -/

namespace FareyVertex

section Map

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Push a Farey vertex forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def map (φ : R →+* S) (v : FareyVertex R) : FareyVertex S :=
  mk (φ v.fst) (φ v.snd) (v.coprime.map φ)

lemma map_def (φ : R →+* S) (v : FareyVertex R) :
    v.map φ = mk (φ v.fst) (φ v.snd) (v.coprime.map φ) := rfl

@[simp, grind =]
theorem map_fst (φ : R →+* S) (v : FareyVertex R) : (v.map φ).fst = φ v.fst := rfl

@[simp, grind =]
theorem map_snd (φ : R →+* S) (v : FareyVertex R) : (v.map φ).snd = φ v.snd := rfl

@[simp]
theorem map_id (v : FareyVertex R) : v.map (RingHom.id R) = v := by ext <;> rfl

@[simp]
theorem map_comp (ψ : S →+* T) (φ : R →+* S) (v : FareyVertex R) :
    v.map (ψ.comp φ) = (v.map φ).map ψ := by ext <;> rfl

@[simp]
theorem map_e1 (φ : R →+* S) : (e1 : FareyVertex R).map φ = e1 := by ext <;> simp

@[simp]
theorem map_e2 (φ : R →+* S) : (e2 : FareyVertex R).map φ = e2 := by ext <;> simp

@[simp]
theorem map_neg (φ : R →+* S) (v : FareyVertex R) : (-v).map φ = -(v.map φ) := by ext <;> simp

@[simp]
theorem map_units_smul (φ : R →+* S) (lam : Rˣ) (v : FareyVertex R) :
    (lam • v).map φ = (Units.map φ.toMonoidHom lam) • (v.map φ) := by ext <;> simp

@[simp]
theorem map_sl2_smul (φ : R →+* S) (A : SL(2, R)) (v : FareyVertex R) :
    (A.map φ) • (v.map φ) = (A • v).map φ := by ext <;> simp

/-- Equivalence of `FareyVertex` types induced by a ring isomorphism `e : R ≃+* S`. -/
@[expose] def ringEquiv (e : R ≃+* S) : FareyVertex R ≃ FareyVertex S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

@[simp, grind =]
theorem ringEquiv_apply (e : R ≃+* S) (v : FareyVertex R) :
    ringEquiv e v = v.map e.toRingHom := rfl

@[simp, grind =]
theorem ringEquiv_symm_apply (e : R ≃+* S) (v : FareyVertex S) :
    (ringEquiv e).symm v = v.map e.symm.toRingHom := rfl

end Map

end FareyVertex

namespace fareyDigraph

section MapHom

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Digraph homomorphism `(fareyDigraph R).Hom (fareyDigraph S)` induced by `φ : R →+* S`. -/
@[expose] def mapHom (φ : R →+* S) : (fareyDigraph R).Hom (fareyDigraph S) where
  toFun := FareyVertex.map φ
  map_rel' {u v} h := by
    rw [fareyDigraph_adj] at h ⊢
    simp only [FareyVertex.map_fst, FareyVertex.map_snd]
    rw [← map_mul, ← map_mul, ← map_sub, h, map_one]

lemma mapHom_def (φ : R →+* S) : (mapHom φ : FareyVertex R → FareyVertex S) = FareyVertex.map φ :=
  rfl

@[simp, grind =]
theorem mapHom_apply (φ : R →+* S) (v : FareyVertex R) : mapHom φ v = v.map φ := rfl

@[simp]
theorem mapHom_id : mapHom (RingHom.id R) = RelHom.id (fareyDigraph R).Adj := by ext v <;> simp

theorem mapHom_comp (ψ : S →+* T) (φ : R →+* S) :
    mapHom (ψ.comp φ) = (mapHom ψ).comp (mapHom φ) := by ext v <;> simp

end MapHom

end fareyDigraph

/-- Digraph isomorphism `(fareyDigraph R).Iso (fareyDigraph S)` induced by `e : R ≃+* S`. -/
@[expose] def fareyDigraphRingEquivIso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (fareyDigraph R).Iso (fareyDigraph S) where
  toEquiv := FareyVertex.ringEquiv e
  map_rel_iff' {u v} := by
    simp only [FareyVertex.ringEquiv_apply, fareyDigraph_adj, FareyVertex.map_fst,
      FareyVertex.map_snd]
    rw [← map_mul, ← map_mul, ← map_sub, ← e.map_one]
    exact e.injective.eq_iff

@[simp, grind =]
theorem fareyDigraphRingEquivIso_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (v : FareyVertex R) : fareyDigraphRingEquivIso e v = v.map e.toRingHom := rfl

@[simp, grind =]
theorem fareyDigraphRingEquivIso_symm_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (v : FareyVertex S) : (fareyDigraphRingEquivIso e).symm v = v.map e.symm.toRingHom := rfl

/-! ### Ring Products and Digraph Tensor Products -/

section ProductIso

/-- Coprimality in a product ring `R × S` decomposes componentwise. -/
theorem FareyVertex.isCoprime_prod_iff {R S : Type*} [CommRing R] [CommRing S] {x y : R × S} :
    IsCoprime x y ↔ IsCoprime x.1 y.1 ∧ IsCoprime x.2 y.2 := by
  constructor
  · intro h
    exact ⟨h.map (RingHom.fst R S), h.map (RingHom.snd R S)⟩
  · rintro ⟨⟨a₁, b₁, h₁⟩, ⟨a₂, b₂, h₂⟩⟩
    exact ⟨(a₁, a₂), (b₁, b₂), Prod.ext h₁ h₂⟩

/-- Canonical equivalence `FareyVertex (R × S) ≃ FareyVertex R × FareyVertex S`. -/
@[expose] def fareyVertexProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    FareyVertex (R × S) ≃ FareyVertex R × FareyVertex S where
  toFun v := (v.map (RingHom.fst R S), v.map (RingHom.snd R S))
  invFun p :=
    FareyVertex.mk (p.1.fst, p.2.fst) (p.1.snd, p.2.snd)
      (FareyVertex.isCoprime_prod_iff.mpr ⟨p.1.coprime, p.2.coprime⟩)
  left_inv v := by ext <;> rfl
  right_inv p := Prod.ext (by ext <;> rfl) (by ext <;> rfl)

@[simp, grind =]
theorem fareyVertexProdEquiv_apply_fst {R S : Type*} [CommRing R] [CommRing S]
    (v : FareyVertex (R × S)) :
    (fareyVertexProdEquiv R S v).1 = v.map (RingHom.fst R S) := rfl

@[simp, grind =]
theorem fareyVertexProdEquiv_apply_snd {R S : Type*} [CommRing R] [CommRing S]
    (v : FareyVertex (R × S)) :
    (fareyVertexProdEquiv R S v).2 = v.map (RingHom.snd R S) := rfl

@[simp, grind =]
theorem fareyVertexProdEquiv_symm_fst {R S : Type*} [CommRing R] [CommRing S]
    (p : FareyVertex R × FareyVertex S) :
    ((fareyVertexProdEquiv R S).symm p).fst = (p.1.fst, p.2.fst) := rfl

@[simp, grind =]
theorem fareyVertexProdEquiv_symm_snd {R S : Type*} [CommRing R] [CommRing S]
    (p : FareyVertex R × FareyVertex S) :
    ((fareyVertexProdEquiv R S).symm p).snd = (p.1.snd, p.2.snd) := rfl

/-- Canonical digraph isomorphism between `fareyDigraph (R × S)` and the tensor product
`(fareyDigraph R).tensorProd (fareyDigraph S)`. -/
@[expose] def fareyDigraphProdIso (R S : Type*) [CommRing R] [CommRing S] :
    (fareyDigraph (R × S)).Iso ((fareyDigraph R).tensorProd (fareyDigraph S)) where
  toEquiv := fareyVertexProdEquiv R S
  map_rel_iff' {u v} := by
    rw [Digraph.tensorProd_adj, fareyDigraph_adj, fareyDigraph_adj, fareyDigraph_adj]
    simp only [fareyVertexProdEquiv_apply_fst, fareyVertexProdEquiv_apply_snd, FareyVertex.map_fst,
      FareyVertex.map_snd, RingHom.coe_fst, RingHom.coe_snd]
    rw [Prod.ext_iff]
    rfl

@[simp, grind =]
theorem fareyDigraphProdIso_apply {R S : Type*} [CommRing R] [CommRing S]
    (v : FareyVertex (R × S)) :
    fareyDigraphProdIso R S v = (v.map (RingHom.fst R S), v.map (RingHom.snd R S)) := rfl

@[simp, grind =]
theorem fareyDigraphProdIso_symm_apply {R S : Type*} [CommRing R] [CommRing S]
    (p : FareyVertex R × FareyVertex S) :
    (fareyDigraphProdIso R S).symm p = (fareyVertexProdEquiv R S).symm p := rfl

variable {R S : Type*} [CommRing R] [CommRing S]

theorem outDegree_fareyDigraph_prod [Fintype R] [Fintype S] (v : FareyVertex (R × S)) :
    (fareyDigraph (R × S)).outDegree v =
      (fareyDigraph R).outDegree (v.map (RingHom.fst R S)) *
        (fareyDigraph S).outDegree (v.map (RingHom.snd R S)) := by
  rw [← (fareyDigraphProdIso R S).outDegree_eq v]
  simpa [fareyDigraphProdIso_apply] using
    (fareyDigraph R).outDegree_tensorProd (fareyDigraph S) (fareyDigraphProdIso R S v)

theorem inDegree_fareyDigraph_prod [Fintype R] [Fintype S] (v : FareyVertex (R × S)) :
    (fareyDigraph (R × S)).inDegree v =
      (fareyDigraph R).inDegree (v.map (RingHom.fst R S)) *
        (fareyDigraph S).inDegree (v.map (RingHom.snd R S)) := by
  rw [← (fareyDigraphProdIso R S).inDegree_eq v]
  simpa [fareyDigraphProdIso_apply] using
    (fareyDigraph R).inDegree_tensorProd (fareyDigraph S) (fareyDigraphProdIso R S v)

theorem arcCount_fareyDigraph_prod [Fintype R] [Fintype S] :
    (fareyDigraph (R × S)).arcCount =
      (fareyDigraph R).arcCount * (fareyDigraph S).arcCount := by
  rw [← (fareyDigraphProdIso R S).arcCount_eq]
  exact (fareyDigraph R).arcCount_tensorProd (fareyDigraph S)

theorem card_finWalk_fareyDigraph_prod [Fintype R] [Fintype S] (m : ℕ) :
    Fintype.card ((fareyDigraph (R × S)).FinWalk m) =
      Fintype.card ((fareyDigraph R).FinWalk m) * Fintype.card ((fareyDigraph S).FinWalk m) := by
  rw [← (fareyDigraphProdIso R S).card_finWalk_eq m,
    Digraph.card_finWalk_tensorProd (fareyDigraph R) (fareyDigraph S) m]

end ProductIso

/-! ### `ZMod n` Specializations, Chinese Remainder, and Reduction Surjectivity -/

section ZModSpecialization

/-- In `ZMod n` (`n ≠ 0`), two residues `a, b` are coprime in the ring if and only if
`gcd (gcd a.val b.val) n = 1`. -/
theorem isCoprime_zmod_iff_gcd {n : ℕ} [NeZero n] (a b : ZMod n) :
    IsCoprime a b ↔ Nat.gcd (Nat.gcd a.val b.val) n = 1 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    set d : ℕ := Nat.gcd (Nat.gcd a.val b.val) n
    have hdn : d ∣ n := Nat.gcd_dvd_right _ _
    have hda : d ∣ a.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hdb : d ∣ b.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    let φ : ZMod n →+* ZMod d := ZMod.castHom hdn (ZMod d)
    have hφa : φ a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hda
    have hφb : φ b = 0 := by
      rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdb
    have h10 : (1 : ZMod d) = 0 := by
      have hcongr := congrArg φ hxy
      simpa [map_add, map_mul, map_one, hφa, hφb] using hcongr.symm
    have hd1 : d ∣ 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h10
    exact Nat.dvd_one.mp hd1
  · intro hg
    set g : ℕ := Nat.gcd a.val b.val
    have hcop : Nat.Coprime g n := hg
    obtain ⟨u, v, huv⟩ : IsCoprime (g : ℤ) (n : ℤ) := hcop.isCoprime
    have hgab : (g : ℤ) = (a.val : ℤ) * (Nat.gcdA a.val b.val) +
        (b.val : ℤ) * (Nat.gcdB a.val b.val) := Nat.gcd_eq_gcd_ab a.val b.val
    refine ⟨((u * Nat.gcdA a.val b.val : ℤ) : ZMod n),
        ((u * Nat.gcdB a.val b.val : ℤ) : ZMod n), ?_⟩
    have hz : (((u * Nat.gcdA a.val b.val : ℤ) : ZMod n) * (a.val : ZMod n) +
        ((u * Nat.gcdB a.val b.val : ℤ) : ZMod n) * (b.val : ZMod n)) = 1 := by
      have hc := congrArg (Int.castRingHom (ZMod n)) huv
      have hg' : (g : ZMod n) =
          (a.val : ZMod n) * (Nat.gcdA a.val b.val : ZMod n) +
            (b.val : ZMod n) * (Nat.gcdB a.val b.val : ZMod n) := by
        simpa [map_add, map_mul] using congrArg (Int.castRingHom (ZMod n)) hgab
      simp only [Int.coe_castRingHom, map_add, map_mul, map_natCast, map_one,
        ZMod.natCast_self, mul_zero, add_zero] at hc
      push_cast
      rw [← hc]
      calc
        ((u : ZMod n) * (Nat.gcdA a.val b.val : ZMod n)) * (a.val : ZMod n) +
            ((u : ZMod n) * (Nat.gcdB a.val b.val : ZMod n)) * (b.val : ZMod n)
            = (u : ZMod n) * ((a.val : ZMod n) * (Nat.gcdA a.val b.val : ZMod n) +
                (b.val : ZMod n) * (Nat.gcdB a.val b.val : ZMod n)) := by ring
        _ = (u : ZMod n) * (g : ZMod n) := by rw [← hg']
    simpa [ZMod.natCast_zmod_val] using hz

/-- Computable equivalence between `FareyVertex (ZMod n)` and pairs satisfying the GCD criterion,
allowing finite cardinality calculations by `decide`. -/
@[expose] def fareyVertexZModEquivGcd (n : ℕ) [NeZero n] :
    FareyVertex (ZMod n) ≃ { p : ZMod n × ZMod n // Nat.gcd (Nat.gcd p.1.val p.2.val) n = 1 } where
  toFun v := ⟨(v.fst, v.snd), (isCoprime_zmod_iff_gcd v.fst v.snd).mp v.coprime⟩
  invFun p := FareyVertex.mk p.1.1 p.1.2 ((isCoprime_zmod_iff_gcd p.1.1 p.1.2).mpr p.2)
  left_inv v := by ext <;> rfl
  right_inv p := Subtype.ext (Prod.ext rfl rfl)

/-- Chinese remainder isomorphism for Farey directed graphs: for coprime `m` and `n`,
`fareyDigraph (ZMod (m * n))` is isomorphic to `(fareyDigraph (ZMod m)).tensorProd
(fareyDigraph (ZMod n))`. -/
@[expose] def fareyDigraphZModMulIso {m n : ℕ} (h : m.Coprime n) :
    (fareyDigraph (ZMod (m * n))).Iso
      ((fareyDigraph (ZMod m)).tensorProd (fareyDigraph (ZMod n))) :=
  (fareyDigraphRingEquivIso (ZMod.chineseRemainder h)).trans (fareyDigraphProdIso (ZMod m) (ZMod n))

@[simp, grind =]
theorem fareyDigraphZModMulIso_apply_fst {m n : ℕ} (h : m.Coprime n)
    (v : FareyVertex (ZMod (m * n))) :
    (fareyDigraphZModMulIso h v).1 = v.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)) := by
  ext <;> simp [fareyDigraphZModMulIso, ZMod.chineseRemainder, ZMod.castHom_apply,
    Prod.fst_zmod_cast]

@[simp, grind =]
theorem fareyDigraphZModMulIso_apply_snd {m n : ℕ} (h : m.Coprime n)
    (v : FareyVertex (ZMod (m * n))) :
    (fareyDigraphZModMulIso h v).2 = v.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)) := by
  ext <;> simp [fareyDigraphZModMulIso, ZMod.chineseRemainder, ZMod.castHom_apply,
    Prod.snd_zmod_cast]

theorem card_fareyVertex_zmod_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Fintype.card (FareyVertex (ZMod (m * n))) =
      Fintype.card (FareyVertex (ZMod m)) * Fintype.card (FareyVertex (ZMod n)) := by
  have hmn : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [Fintype.card_congr (fareyDigraphZModMulIso h).toEquiv, Fintype.card_prod]

theorem card_finWalk_fareyDigraph_zmod_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (k : ℕ) :
    Fintype.card ((fareyDigraph (ZMod (m * n))).FinWalk k) =
      Fintype.card ((fareyDigraph (ZMod m)).FinWalk k) *
        Fintype.card ((fareyDigraph (ZMod n)).FinWalk k) := by
  have hmn : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [← (fareyDigraphZModMulIso h).card_finWalk_eq k,
    Digraph.card_finWalk_tensorProd (fareyDigraph (ZMod m)) (fareyDigraph (ZMod n)) k]

end ZModSpecialization

namespace FareyVertex

section ReductionSurjectivity

private lemma lift_coprime_nat {x y d : ℕ} (hy : y ≠ 0) (h : Nat.gcd (Nat.gcd x y) d = 1) :
    ∃ x' : ℕ, Nat.Coprime x' y ∧ (x' : ZMod d) = (x : ZMod d) := by
  let l : List ℕ := y.primeFactorsList.filter fun p ↦ !(decide (p ∣ x))
  let k : ℕ := l.prod
  refine ⟨x + k * d, Nat.coprime_of_dvd fun p hp hpx hpy ↦ ?_, by push_cast; simp⟩
  have hmem : p ∈ y.primeFactorsList := Nat.mem_primeFactorsList'.mpr ⟨hp, hpy, hy⟩
  by_cases hpx0 : p ∣ x
  · have hpkd : p ∣ k * d := (Nat.dvd_add_right hpx0).mp hpx
    rcases hp.dvd_mul.mp hpkd with hpk | hpd
    · have hp_mem : p ∈ l :=
        mem_list_primes_of_dvd_prod hp.prime (fun q hq ↦
          (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1).prime) hpk
      have hnot : ¬ p ∣ x := by simpa [l] using (List.mem_filter.mp hp_mem).2
      exact hnot hpx0
    · have hp1 : p ∣ 1 := h ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx0 hpy) hpd
      exact hp.ne_one (Nat.dvd_one.mp hp1)
  · have hpl : p ∈ l := List.mem_filter.mpr ⟨hmem, by simpa using hpx0⟩
    have hpk : p ∣ k := List.dvd_prod hpl
    have hpkd : p ∣ k * d := dvd_mul_of_dvd_left hpk d
    exact hpx0 ((Nat.dvd_add_left hpkd).mp hpx)

/-- Reduction `FareyVertex ℤ → FareyVertex (ZMod n)` is surjective for every `n : ℕ`. -/
theorem map_intCast_zmod_surjective (n : ℕ) :
    Function.Surjective (FareyVertex.map (Int.castRingHom (ZMod n))) := by
  intro v
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨v, ?_⟩
    ext
    · change (v.fst : ℤ) = v.fst; simp
    · change (v.snd : ℤ) = v.snd; simp
  · have hn : NeZero n := ⟨hn0⟩
    rcases eq_or_ne n 1 with rfl | _
    · refine ⟨e1, ?_⟩
      ext <;> exact Subsingleton.elim _ _
    · by_cases hvsnd : v.snd = 0
      · have hcop : Nat.gcd v.fst.val n = 1 := by
          have hg := (isCoprime_zmod_iff_gcd v.fst v.snd).mp v.coprime
          simpa [hvsnd] using hg
        refine ⟨mk (v.fst.val : ℤ) (n : ℤ) (Nat.Coprime.isCoprime hcop), ?_⟩
        ext
        · simp
        · simp [hvsnd]
      · have hy : v.snd.val ≠ 0 := mt (ZMod.val_eq_zero v.snd).mp hvsnd
        have hg := (isCoprime_zmod_iff_gcd v.fst v.snd).mp v.coprime
        obtain ⟨x', hx'cop, hx'mod⟩ := lift_coprime_nat hy hg
        refine ⟨mk (x' : ℤ) (v.snd.val : ℤ) (Nat.Coprime.isCoprime hx'cop), ?_⟩
        ext
        · simp [hx'mod]
        · simp

/-- Whenever `m ∣ n`, modular reduction `FareyVertex (ZMod n) → FareyVertex (ZMod m)` is
surjective. -/
theorem map_zmod_castHom_surjective {m n : ℕ} (h : m ∣ n) :
    Function.Surjective (FareyVertex.map (ZMod.castHom h (ZMod m))) := by
  intro v
  obtain ⟨w, hw⟩ := map_intCast_zmod_surjective m v
  refine ⟨w.map (Int.castRingHom (ZMod n)), ?_⟩
  rw [← map_comp, ← hw]
  have hcomp : (ZMod.castHom h (ZMod m)).comp (Int.castRingHom (ZMod n)) =
      Int.castRingHom (ZMod m) := RingHom.ext_int _ _
  rw [hcomp]

/-- Prime-power reduction `FareyVertex (ZMod (p ^ r)) → FareyVertex (ZMod (p ^ s))` is surjective
for all `s ≤ r`. -/
theorem map_zmod_pow_surjective (p : ℕ) {r s : ℕ} (hsr : s ≤ r) :
    Function.Surjective (FareyVertex.map (ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)))) :=
  map_zmod_castHom_surjective (Nat.pow_dvd_pow p hsr)

end ReductionSurjectivity

end FareyVertex

/-! ### Indexed Walk Transport and Universal 6-Cycle -/

namespace fareyDigraph

section WalkTransport

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Push an indexed walk in `fareyDigraph R` forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def mapFinWalk (φ : R →+* S) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (fareyDigraph S).FinWalk m :=
  (mapHom φ).mapFinWalk w

@[simp, grind =]
theorem mapFinWalk_apply (φ : R →+* S) {m : ℕ} (w : (fareyDigraph R).FinWalk m)
    (i : Fin (m + 1)) : mapFinWalk φ w i = (w i).map φ := rfl

@[simp]
theorem mapFinWalk_head (φ : R →+* S) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (mapFinWalk φ w).head = w.head.map φ := rfl

@[simp]
theorem mapFinWalk_last (φ : R →+* S) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (mapFinWalk φ w).last = w.last.map φ := rfl

/-- Transport an indexed walk in `fareyDigraph R` by left action of `A : SL(2, R)`. -/
@[expose] def smulFinWalk (A : SL(2, R)) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (fareyDigraph R).FinWalk m :=
  (sl2Iso A).mapFinWalkEquiv m w

@[simp, grind =]
theorem smulFinWalk_apply (A : SL(2, R)) {m : ℕ} (w : (fareyDigraph R).FinWalk m)
    (i : Fin (m + 1)) : smulFinWalk A w i = A • w i := rfl

@[simp]
theorem smulFinWalk_head (A : SL(2, R)) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (smulFinWalk A w).head = A • w.head := rfl

@[simp]
theorem smulFinWalk_last (A : SL(2, R)) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    (smulFinWalk A w).last = A • w.last := rfl

@[simp]
theorem smulFinWalk_one {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    smulFinWalk (1 : SL(2, R)) w = w := by ext i <;> simp

theorem smulFinWalk_mul (A B : SL(2, R)) {m : ℕ} (w : (fareyDigraph R).FinWalk m) :
    smulFinWalk (A * B) w = smulFinWalk A (smulFinWalk B w) := by ext i <;> simp [mul_smul]

end WalkTransport

section SixCycle

/-- The canonical closed indexed walk of length `6` in `fareyDigraph R`:
`(1, 0) → (1, 1) → (0, 1) → (-1, 0) → (-1, -1) → (0, -1) → (1, 0)`. -/
@[expose] def sixCycleWalk (R : Type*) [CommRing R] : (fareyDigraph R).FinWalk 6 where
  toFun :=
    let d : FareyVertex R := FareyVertex.mk 1 1 isCoprime_one_left
    ![FareyVertex.e1, d, FareyVertex.e2, -FareyVertex.e1, -d, -FareyVertex.e2, FareyVertex.e1]
  adj' i := by fin_cases i <;> simp [fareyDigraph_adj]

theorem sixCycleWalk_closed (R : Type*) [CommRing R] :
    (sixCycleWalk R).head = FareyVertex.e1 ∧ (sixCycleWalk R).last = FareyVertex.e1 := ⟨rfl, rfl⟩

end SixCycle

/-! ### Concrete Witnesses over `ZMod 2`, `ZMod 3`, `ZMod 4`, and `ZMod 6` -/

section Witnesses

private theorem zmod_gcd_coprime_three :
    Nat.gcd (Nat.gcd (1 : ZMod 3).val (1 : ZMod 3).val) 3 = 1 := by decide

private theorem zmod_gcd_one_two_three :
    Nat.gcd (Nat.gcd (1 : ZMod 3).val (2 : ZMod 3).val) 3 = 1 := by decide

theorem fareyDigraph_zmod_two_isSymmetric :
    (fareyDigraph (ZMod 2)).IsSymmetric ∧ ¬ (fareyDigraph (ZMod 2)).IsOriented := by
  have h20 : (2 : ZMod 2) = 0 := by decide
  exact ⟨isSymmetric_iff_two_eq_zero.mpr h20, fun h ↦ (isOriented_iff_two_ne_zero.mp h) h20⟩

theorem fareyDigraph_zmod_three_isOriented :
    (fareyDigraph (ZMod 3)).IsLoopless ∧ (fareyDigraph (ZMod 3)).IsOriented ∧
      ¬ (fareyDigraph (ZMod 3)).IsSymmetric := by
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  exact ⟨isLoopless_iff_nontrivial.mpr inferInstance, isOriented_iff_two_ne_zero.mpr h2ne,
    fun h ↦ h2ne (isSymmetric_iff_two_eq_zero.mp h)⟩

theorem card_fareyVertex_zmod_two : Fintype.card (FareyVertex (ZMod 2)) = 3 := by
  rw [Fintype.card_congr (fareyVertexZModEquivGcd 2)]; decide

theorem card_fareyVertex_zmod_three : Fintype.card (FareyVertex (ZMod 3)) = 8 := by
  rw [Fintype.card_congr (fareyVertexZModEquivGcd 3)]; decide

theorem card_fareyVertex_zmod_four : Fintype.card (FareyVertex (ZMod 4)) = 12 := by
  rw [Fintype.card_congr (fareyVertexZModEquivGcd 4)]; decide

theorem card_fareyVertex_zmod_six : Fintype.card (FareyVertex (ZMod 6)) = 24 := by
  have hcop : Nat.Coprime 2 3 := by decide
  rw [card_fareyVertex_zmod_mul hcop, card_fareyVertex_zmod_two, card_fareyVertex_zmod_three]

private theorem zmod_four_isCoprime_witness :
    (∃ v : FareyVertex (ZMod 4), v.fst = 1 ∧ v.snd = 2) ∧ ¬ IsCoprime (2 : ZMod 4) 2 := by
  refine ⟨⟨FareyVertex.mk 1 2 ((isCoprime_zmod_iff_gcd 1 2).mpr (by decide)), rfl, rfl⟩, ?_⟩
  rw [isCoprime_zmod_iff_gcd]
  decide

-- Concrete `SL(2, ZMod 3)` transitivity witness sending `(e1, e2)` to the non-basis directed
-- edge `(1, 1) → (1, 2)`.
private theorem zmod_three_sl2_edge_witness :
    ∃ (u v : FareyVertex (ZMod 3)) (A : SL(2, ZMod 3)),
      u ≠ FareyVertex.e1 ∧ v ≠ FareyVertex.e2 ∧
        (fareyDigraph (ZMod 3)).Adj u v ∧
          A • (FareyVertex.e1 : FareyVertex (ZMod 3)) = u ∧ A • FareyVertex.e2 = v ∧
            ∀ B : SL(2, ZMod 3),
              B • (FareyVertex.e1 : FareyVertex (ZMod 3)) = u → B • FareyVertex.e2 = v → B = A := by
  let u : FareyVertex (ZMod 3) :=
    FareyVertex.mk 1 1 ((isCoprime_zmod_iff_gcd 1 1).mpr zmod_gcd_coprime_three)
  let v : FareyVertex (ZMod 3) :=
    FareyVertex.mk 1 2 ((isCoprime_zmod_iff_gcd 1 2).mpr zmod_gcd_one_two_three)
  have hadj : (fareyDigraph (ZMod 3)).Adj u v := by
    rw [fareyDigraph_adj]
    decide
  obtain ⟨A, ⟨hA1, hA2⟩, hAu⟩ := existsUnique_sl2_smul_e1_e2 hadj
  refine ⟨u, v, A, ?_, ?_, hadj, hA1, hA2, fun B hB1 hB2 ↦ hAu B ⟨hB1, hB2⟩⟩
  · intro h
    have h0 : (1 : ZMod 3) = 0 := congrArg FareyVertex.snd h
    exact (by decide : (1 : ZMod 3) ≠ 0) h0
  · intro h
    have h0 : (1 : ZMod 3) = 0 := congrArg FareyVertex.fst h
    exact (by decide : (1 : ZMod 3) ≠ 0) h0

end Witnesses

end fareyDigraph

end PaperLib
