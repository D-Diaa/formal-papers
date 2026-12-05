module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import PaperLib.RepresentationTheory.VirasoroModule.VermaModule

/-!
# Positive-Mode Annihilation and Simple Highest-Weight Modules

This file proves `isSimpleHighestWeightModule_of_posTail_zero_annihilator`:
over an algebraically closed field $K$ of characteristic zero with scalar central action, every
irreducible Virasoro module $L$ possessing a nonzero vector annihilated by
$\mathfrak{V}_+^{(0)} = \bigoplus_{i \ge 1} K\mathtt{l}_i$ is a simple highest-weight module
$L(h, c)$.

To prove this purely algebraically (without uncountability assumptions on $K$), we form the
polynomial $\mathfrak{V}_+$-module `PolyZeroMod K` ($K[X]$ with $\mathtt{l}_0 \cdot P = XP$ and
$\mathtt{l}_i \cdot P = 0$ for $i \ge 1$) and track the combined degree-weight functional
$2 \deg_X(Q_{\mathbf{m}}) + \deg(\mathbf{m})$ on PBW coordinates of
`InducedCentral K θ (PolyZeroMod K)`. Under any positive mode $\mathtt{l}_p$, only the diagonal
commutator $[\mathtt{l}_p, \mathtt{l}_{-p}] = -2p\mathtt{l}_0 + \cdots$ increases
$2 \deg_X + \deg$ by $+1$, forcing every nonzero submodule of `InducedCentral K θ (PolyZeroMod K)`
to contain a nonzero polynomial $P(\mathtt{l}_0) \cdot 1 \neq 0$ (`exists_poly_mem_of_ne_bot`).
Since `InducedCentral K θ (PolyZeroMod K)` is never irreducible, the kernel of the canonical
surjection onto $L$ produces a nonzero polynomial annihilating $v_0$ under $\mathtt{l}_0$
(`exists_poly_zero_mode_annihilator`), and `Module.End.exists_eigenvalue` over `[IsAlgClosed K]`
extracts a genuine highest-weight vector.

## Main declarations

* `VirasoroAlgebra.PolyZeroMod`: free $K[\mathtt{l}_0]$-module killed by $\mathfrak{V}_+^{(0)}$.
* `VirasoroAlgebra.exists_poly_zero_mode_annihilator`: any simple Virasoro module with central
  charge $\theta$ and nonzero $\mathfrak{V}_+^{(0)}$-annihilated vector $v_0$ satisfies
  $P(\mathtt{l}_0) v_0 = 0$ for some $P \neq 0$.
* `VirasoroAlgebra.isSimpleHighestWeightModule_of_posTail_zero_annihilator`: every simple Virasoro
  module over an uncountable algebraically closed field `K` of characteristic zero possessing a
  nonzero $\mathfrak{V}_+^{(0)}$-annihilated vector is a simple highest-weight module.
-/

public section

open AddMonoidAlgebra (coeff)
open Polynomial (X coeff_X_mul natDegree_smul_le natDegree_add_le_of_degree_le aeval)
open TauCeti.UniversalEnvelopingAlgebra (representation representation_ι_apply
  asModule isScalarTower_asModule asModule_smul_def asModule_ι_smul
  smul_mem_of_forall_ι_smul_mem)

namespace VirasoroAlgebra

section PosTailZeroCharacterization

/-- Polynomial representation `K[X]` of `nonnegSubalgebra K` on which `l_0` acts as multiplication
by `X` and `l_i` (`i ≥ 1`) acts by `0`. -/
structure PolyZeroMod (K : Type*) [Field K] where
  /-- Underlying polynomial. -/
  poly : Polynomial K

namespace PolyZeroMod

section Basic
variable {K : Type*} [Field K]

@[ext] theorem ext {a b : PolyZeroMod K} (h : a.poly = b.poly) : a = b := by
  cases a; cases b; congr

noncomputable instance instAddCommGroup : AddCommGroup (PolyZeroMod K) where
  zero := ⟨0⟩
  add a b := ⟨a.poly + b.poly⟩
  neg a := ⟨-a.poly⟩
  sub a b := ⟨a.poly - b.poly⟩
  nsmul k a := ⟨k • a.poly⟩
  zsmul k a := ⟨k • a.poly⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

noncomputable instance instModule : Module K (PolyZeroMod K) where
  smul r a := ⟨r • a.poly⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem poly_zero : (0 : PolyZeroMod K).poly = 0 := by rfl

@[simp] theorem poly_add (a b : PolyZeroMod K) : (a + b).poly = a.poly + b.poly := by rfl

@[simp] theorem poly_neg (a : PolyZeroMod K) : (-a).poly = -a.poly := by rfl

@[simp] theorem poly_smul (r : K) (a : PolyZeroMod K) : (r • a).poly = r • a.poly := by rfl

instance instNontrivial : Nontrivial (PolyZeroMod K) :=
  ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg poly h)⟩⟩

end Basic

/-- Canonical `K`-linear equivalence `PolyZeroMod K ≃ₗ[K] Polynomial K`. -/
noncomputable def equiv (K : Type*) [Field K] : PolyZeroMod K ≃ₗ[K] Polynomial K where
  toFun a := a.poly
  invFun P := ⟨P⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply {K : Type*} [Field K] (a : PolyZeroMod K) :
    equiv K a = a.poly := by rfl

@[simp] theorem equiv_symm_apply {K : Type*} [Field K] (P : Polynomial K) :
    (equiv K).symm P = ⟨P⟩ := by rfl

section Lie
variable {K : Type*} [Field K] [CharZero K]

noncomputable instance instLieRingModule :
    LieRingModule (nonnegSubalgebra K) (PolyZeroMod K) where
  bracket x a := ⟨(x.1.toFinsupp (some 0) • X) * a.poly⟩
  add_lie _ _ _ := ext <| by simp [add_smul, add_mul]
  lie_add _ _ _ := ext <| by simp [mul_add]
  leibniz_lie x y a := ext <| by
    change (x.1.toFinsupp (some 0) • X) * ((y.1.toFinsupp (some 0) • X) * a.poly) =
      ((⁅x, y⁆ : nonnegSubalgebra K).1.toFinsupp (some 0) • X) * a.poly +
        (y.1.toFinsupp (some 0) • X) * ((x.1.toFinsupp (some 0) • X) * a.poly)
    rw [nonneg_lie_toFinsupp_some_zero, zero_smul, zero_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; rw [zero_add, smul_comm]

noncomputable instance instLieModule :
    LieModule K (nonnegSubalgebra K) (PolyZeroMod K) where
  smul_lie c x a := ext <| by
    change (((c • x.1).toFinsupp (some 0) • X) * a.poly) =
      c • ((x.1.toFinsupp (some 0) • X) * a.poly)
    rw [toFinsupp_smul, Finsupp.smul_apply, smul_assoc, Algebra.smul_mul_assoc]
  lie_smul c x a := ext <| by
    change ((x.1.toFinsupp (some 0) • X) * (c • a.poly)) =
      c • ((x.1.toFinsupp (some 0) • X) * a.poly)
    rw [Algebra.mul_smul_comm]

@[simp] theorem lie_nonnegGen_zero (a : PolyZeroMod K) :
    ⁅nonnegGen K 0, a⁆ = ⟨X * a.poly⟩ :=
  ext <| by
    change (((nonnegGen K 0).1.toFinsupp (some 0) • X) * a.poly) = X * a.poly
    rw [coe_nonnegGen]; simp

@[simp] theorem lie_nonnegGen_of_pos {i : ℕ} (hi : 1 ≤ i) (a : PolyZeroMod K) :
    ⁅nonnegGen K i, a⁆ = 0 :=
  ext <| by
    change (((nonnegGen K i).1.toFinsupp (some 0) • X) * a.poly) = 0
    rw [coe_nonnegGen, toFinsupp_gen,
      Finsupp.single_eq_of_ne (by intro hc; injection hc; omega), zero_smul, zero_mul]

end Lie

end PolyZeroMod

section PolyDescent

variable {K : Type*} [Field K] [CharZero K] (θ : K)

omit [CharZero K] in
private lemma natDegree_X_mul_le (P : Polynomial K) : (X * P).natDegree ≤ P.natDegree + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma lie_list_sum_poly (x : VirasoroAlgebra K)
    (l : List (InducedCentral K θ (PolyZeroMod K))) :
    ⁅x, l.sum⁆ = (l.map (⁅x, ·⁆)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, lie_add, ih, List.map_cons, List.sum_cons]

private lemma wt_deg_actNegWord_poly {w : List NegIdx} {P : Polynomial K} {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) (actNegWord θ w
      (⟨P⟩ : PolyZeroMod K))).support) :
    NegModeExp.wt m = wordWt w ∧
      2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) (actNegWord θ w
        (⟨P⟩ : PolyZeroMod K)) m).poly).natDegree +
        NegModeExp.deg m ≤ 2 * P.natDegree + w.length := by
  rw [Finsupp.mem_support_iff, pbwEquiv_actNegWord_apply] at hm
  have hrepr : m ∈ ((negBasis K).pbwBasis.repr (negWord K w)).support :=
    Finsupp.mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, zero_smul])
  have hwt := wt_eq_wordWt_of_mem_repr_negWord hrepr
  have hdeg := deg_le_length_of_mem_repr_negWord hrepr
  refine ⟨hwt, ?_⟩
  rw [pbwEquiv_actNegWord_apply, PolyZeroMod.poly_smul]
  dsimp only
  have hpdeg := natDegree_smul_le ((negBasis K).pbwBasis.repr (negWord K w) m) P
  omega

private lemma lie_neg_pbw_poly {z : NegIdx} {y : InducedCentral K θ (PolyZeroMod K)}
    {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K z.1, y⁆).support) :
    ∃ m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) y).support,
      NegModeExp.wt m = (-z.1).toNat + NegModeExp.wt m' ∧
      2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K z.1, y⁆ m).poly).natDegree +
        NegModeExp.deg m ≤
        2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) y m').poly).natDegree +
          NegModeExp.deg m' + 1 := by
  classical
  let fy := inducedCentralPBWEquiv K θ (PolyZeroMod K) y
  have hy : y = ∑ m' ∈ fy.support,
      (inducedCentralPBWEquiv K θ (PolyZeroMod K)).symm (Finsupp.single m' (fy m')) := by
    apply (inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective
    rw [map_sum]; simp only [LinearEquiv.apply_symm_apply]
    exact (Finsupp.sum_single fy).symm
  let g (m' : NegModeExp) : Polynomial K :=
    (inducedCentralPBWEquiv K θ (PolyZeroMod K)
      ⁅gen K z.1, actNegWord θ (sortedWord m') (fy m')⁆ m).poly
  have hpoly_sum : (inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K z.1, y⁆ m).poly =
      ∑ m' ∈ fy.support, g m' := by
    have hmap : PolyZeroMod.equiv K
        ((Finsupp.lapply (R := K) m)
          (inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K z.1, y⁆)) =
        ∑ m' ∈ fy.support, g m' := by
      rw [hy, lie_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [← actNegWord_sortedWord]; rfl
    exact hmap
  have hne_sum : ∑ m' ∈ fy.support, g m' ≠ 0 := by
    rw [← hpoly_sum]; intro h0
    exact Finsupp.mem_support_iff.mp hm (PolyZeroMod.ext h0)
  let S_ne := fy.support.filter fun m' ↦ g m' ≠ 0
  have hSne : S_ne.Nonempty := by
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    exact ⟨m', Finset.mem_filter.mpr ⟨hm', hne⟩⟩
  have hsum_eq : ∑ m' ∈ fy.support, g m' = ∑ m' ∈ S_ne, g m' := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m' hm' hnot ↦ ?_
    exact Classical.not_not.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hm', hne⟩)
  obtain ⟨m₀, hm₀S, hm₀_max⟩ := S_ne.exists_max_image (fun m' ↦ (g m').natDegree) hSne
  obtain ⟨hm₀_fy, hm₀_gne⟩ := Finset.mem_filter.mp hm₀S
  have hsum_deg : (∑ m' ∈ S_ne, g m').natDegree ≤ (g m₀).natDegree := by
    have hfin : ∀ (U : Finset NegModeExp), (∀ m' ∈ U, (g m').natDegree ≤ (g m₀).natDegree) →
        (∑ m' ∈ U, g m').natDegree ≤ (g m₀).natDegree := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact natDegree_add_le_of_degree_le (hall a (Finset.mem_insert_self _ _))
          (ih fun b hb ↦ hall b (Finset.mem_insert_of_mem hb))
    exact hfin S_ne hm₀_max
  have hm_act : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
      (actNegWord θ (z :: sortedWord m₀) (⟨(fy m₀).poly⟩ : PolyZeroMod K))).support := by
    rw [show (⟨(fy m₀).poly⟩ : PolyZeroMod K) = fy m₀ from PolyZeroMod.ext rfl, actNegWord_cons]
    exact Finsupp.mem_support_iff.mpr fun h0 ↦ hm₀_gne (congrArg PolyZeroMod.poly h0)
  obtain ⟨hwt, hdeg⟩ := wt_deg_actNegWord_poly θ hm_act
  rw [wordWt_cons, wordWt_sortedWord] at hwt
  rw [List.length_cons, length_sortedWord] at hdeg
  rw [show (⟨(fy m₀).poly⟩ : PolyZeroMod K) = fy m₀ from PolyZeroMod.ext rfl,
    actNegWord_cons] at hdeg
  refine ⟨m₀, hm₀_fy, hwt, ?_⟩
  have hdeg_tot : ((inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K z.1, y⁆ m).poly).natDegree ≤
      (g m₀).natDegree := by rw [hpoly_sum, hsum_eq]; exact hsum_deg
  dsimp only [g, fy] at hdeg hdeg_tot; omega

private lemma wt_deg_lie_pos_actNegWord_poly :
    ∀ (L : ℕ) (w : List NegIdx), w.length ≤ L → ∀ {r : ℕ} (_ : 1 ≤ r) (P : Polynomial K)
      {m : NegModeExp},
      m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
        ⁅gen K (r : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆).support →
      NegModeExp.wt m + r ≤ wordWt w ∧
        2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
          ⁅gen K (r : ℤ), actNegWord θ w
            (⟨P⟩ : PolyZeroMod K)⁆ m).poly).natDegree + NegModeExp.deg m ≤
          2 * P.natDegree + w.length + 1
  | _, [], _, r, hr, P, m, hm => by
    rw [actNegWord_nil, ← coe_nonnegGen K r, lie_nonneg_includeInducedCentral,
      PolyZeroMod.lie_nonnegGen_of_pos hr, map_zero, map_zero] at hm
    exact absurd hm (Finset.notMem_empty m)
  | L + 1, z :: w, hlen, r, hr, P, m, hm => by
    have hw_len : w.length ≤ L := Nat.le_of_succ_le_succ hlen
    let s := (-z.1).toNat
    have hs : 1 ≤ s := by dsimp [s]; have := z.2; omega
    have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
    let A := ⁅⁅gen K (r : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆
    let B := ⁅gen K z.1, ⁅gen K (r : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆⁆
    have hAB : ⁅gen K (r : ℤ), actNegWord θ (z :: w) (⟨P⟩ : PolyZeroMod K)⁆ = A + B := by
      rw [actNegWord_cons, leibniz_lie]
    have hpartA : A ∈ {y : InducedCentral K θ (PolyZeroMod K) |
        ∀ m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) y).support,
          NegModeExp.wt m' + r ≤ wordWt (z :: w) ∧
          2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) y m').poly).natDegree +
            NegModeExp.deg m' ≤ 2 * P.natDegree + (z :: w).length + 1} := by
      intro m' hm'
      dsimp [A] at hm' ⊢
      rcases lt_trichotomy r s with hrs | hrs_eq | hrs
      · let z' : NegIdx := ⟨(r : ℤ) - s, by omega⟩
        have hA_eq : ⁅⁅gen K (r : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ =
            ((-(s : ℤ) - (r : ℤ) : ℤ) : K) • actNegWord θ (z' :: w) (⟨P⟩ : PolyZeroMod K) := by
          rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie,
            show (r : ℤ) + -(s : ℤ) = z'.1 by dsimp [z']; omega, actNegWord_cons]
        rw [hA_eq, map_smul] at hm' ⊢
        rw [Finsupp.smul_apply, PolyZeroMod.poly_smul]
        obtain ⟨hwt, hdeg⟩ := wt_deg_actNegWord_poly θ (Finsupp.support_smul hm')
        have hz' : (-z'.1).toNat = s - r := by dsimp [z']; omega
        have hpdeg := natDegree_smul_le ((-(s : ℤ) - (r : ℤ) : ℤ) : K)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K) (actNegWord θ (z' :: w)
            (⟨P⟩ : PolyZeroMod K)) m').poly)
        rw [wordWt_cons] at hwt ⊢; simp only [List.length_cons] at hdeg ⊢; omega
      · have hA_eq : ⁅⁅gen K (r : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ =
            ((-2 * (r : K)) * -(wordWt w : K) + ((r : K) ^ 3 - (r : K)) / 12 * θ) •
              actNegWord θ w (⟨P⟩ : PolyZeroMod K) + (-2 * (r : K)) • actNegWord θ w
                (⟨X * P⟩ : PolyZeroMod K) := by
          rw [hzs, ← hrs_eq, lie_gen_neg_gen, add_lie, smul_lie, smul_lie,
            lie_central_inducedCentral, lie_zero_actNegWord, PolyZeroMod.lie_nonnegGen_zero,
            smul_add, smul_neg, smul_smul, smul_smul]
          dsimp only
          push_cast
          rw [← neg_smul, add_smul, show -(-2 * (r : K) * (wordWt w : K)) =
            -2 * (r : K) * -(wordWt w : K) by ring]; abel
        rw [hA_eq, map_add] at hm' ⊢
        rw [Finsupp.add_apply, PolyZeroMod.poly_add]
        by_cases h1 : m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
            (((-2 * (r : K)) * -(wordWt w : K) + ((r : K) ^ 3 - (r : K)) / 12 * θ) •
              actNegWord θ w (⟨P⟩ : PolyZeroMod K))).support
        · obtain ⟨hwt1, hdeg1⟩ := wt_deg_actNegWord_poly θ
            (by rw [map_smul] at h1; exact Finsupp.support_smul h1)
          have hd1 : (((inducedCentralPBWEquiv K θ (PolyZeroMod K)
              (((-2 * (r : K)) * -(wordWt w : K) + ((r : K) ^ 3 - (r : K)) / 12 * θ) •
                actNegWord θ w (⟨P⟩ : PolyZeroMod K))) m').poly).natDegree ≤ P.natDegree := by
            rw [map_smul, Finsupp.smul_apply, PolyZeroMod.poly_smul, pbwEquiv_actNegWord_apply,
              PolyZeroMod.poly_smul]
            exact (natDegree_smul_le _ _).trans (natDegree_smul_le _ _)
          have hd2 : (((inducedCentralPBWEquiv K θ (PolyZeroMod K)
              ((-2 * (r : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K))) m').poly).natDegree ≤
              P.natDegree + 1 := by
            rw [map_smul, Finsupp.smul_apply, PolyZeroMod.poly_smul, pbwEquiv_actNegWord_apply,
              PolyZeroMod.poly_smul]
            exact (natDegree_smul_le _ _).trans
              ((natDegree_smul_le _ _).trans (natDegree_X_mul_le P))
          have htot := natDegree_add_le_of_degree_le (hd1.trans (Nat.le_succ _)) hd2
          have hm'_deg : NegModeExp.deg m' ≤ w.length := by
            have hm'_supp : m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
                (actNegWord θ w (⟨P⟩ : PolyZeroMod K))).support := by
              rw [map_smul] at h1; exact Finsupp.support_smul h1
            rw [Finsupp.mem_support_iff, pbwEquiv_actNegWord_apply] at hm'_supp
            exact deg_le_length_of_mem_repr_negWord
              (Finsupp.mem_support_iff.mpr fun h0 ↦ hm'_supp (by rw [h0, zero_smul]))
          dsimp only [s] at hrs_eq
          rw [wordWt_cons, ← hrs_eq]; omega
        · have h1_zero : ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
              (((-2 * (r : K)) * -(wordWt w : K) + ((r : K) ^ 3 - (r : K)) / 12 * θ) •
                actNegWord θ w (⟨P⟩ : PolyZeroMod K))) m').poly = 0 := by
            rw [Finsupp.notMem_support_iff.mp h1]; rfl
          have hm2 : m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
              ((-2 * (r : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K))).support :=
            (Finset.mem_union.mp (Finsupp.support_add hm')).resolve_left h1
          obtain ⟨hwt2, hdeg2⟩ := wt_deg_actNegWord_poly θ
            (by rw [map_smul] at hm2; exact Finsupp.support_smul hm2)
          rw [h1_zero, zero_add, map_smul, Finsupp.smul_apply, PolyZeroMod.poly_smul]
          have hd2 := natDegree_smul_le (-2 * (r : K))
            ((inducedCentralPBWEquiv K θ (PolyZeroMod K) (actNegWord θ w
              (⟨X * P⟩ : PolyZeroMod K)) m').poly)
          have hxp := natDegree_X_mul_le P
          dsimp only [s] at hrs_eq
          rw [wordWt_cons, ← hrs_eq]; omega
      · have hr' : 1 ≤ r - s := by omega
        have hA_eq : ⁅⁅gen K (r : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ =
            ((-(s : ℤ) - (r : ℤ) : ℤ) : K) • ⁅gen K ((r - s : ℕ) : ℤ), actNegWord θ w
              (⟨P⟩ : PolyZeroMod K)⁆ := by
          rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie,
            show (r : ℤ) + -(s : ℤ) = ((r - s : ℕ) : ℤ) by omega]
        rw [hA_eq, map_smul] at hm' ⊢
        rw [Finsupp.smul_apply, PolyZeroMod.poly_smul]
        obtain ⟨hwt, hdeg⟩ := wt_deg_lie_pos_actNegWord_poly L w hw_len hr' P
          (Finsupp.support_smul hm')
        have hpdeg := natDegree_smul_le ((-(s : ℤ) - (r : ℤ) : ℤ) : K)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
            ⁅gen K ((r - s : ℕ) : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ m').poly)
        rw [wordWt_cons]; omega
    have hpartB : ∀ m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support,
        NegModeExp.wt m' + r ≤ wordWt (z :: w) ∧
          2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m').poly).natDegree +
            NegModeExp.deg m' ≤ 2 * P.natDegree + (z :: w).length + 1 := by
      intro m' hm'; dsimp only [B] at hm' ⊢
      obtain ⟨m₀, hm₀, hwt₀, hdeg₀⟩ := lie_neg_pbw_poly θ hm'
      obtain ⟨hwt1, hdeg1⟩ := wt_deg_lie_pos_actNegWord_poly L w hw_len hr P hm₀
      rw [wordWt_cons]; simp only [List.length_cons]; omega
    rw [hAB, map_add] at hm ⊢
    rw [Finsupp.add_apply, PolyZeroMod.poly_add]
    by_cases hmA : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) A).support
    · obtain ⟨hwA, hdA⟩ := hpartA m hmA
      by_cases hmB : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support
      · obtain ⟨_, hdB⟩ := hpartB m hmB
        refine ⟨hwA, ?_⟩
        have hadd := Polynomial.natDegree_add_le
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K) A m).poly)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m).poly)
        omega
      · rw [show ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m).poly) = 0 by
          rw [Finsupp.notMem_support_iff.mp hmB]; rfl, add_zero]
        exact ⟨hwA, hdA⟩
    · have hmB : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support :=
        (Finset.mem_union.mp (Finsupp.support_add hm)).resolve_left hmA
      rw [show ((inducedCentralPBWEquiv K θ (PolyZeroMod K) A m).poly) = 0 by
        rw [Finsupp.notMem_support_iff.mp hmA]; rfl, zero_add]
      exact hpartB m hmB

private def eraseSplitsZero (z₀ : NegIdx) : List NegIdx → List (List NegIdx)
  | [] => []
  | z :: w => (if z = z₀ then [w] else []) ++ (eraseSplitsZero z₀ w).map (z :: ·)

private lemma eraseSplitsZero_of_pairwise {z₀ : NegIdx} {w : List NegIdx}
    (hw : w.Pairwise (· ≤ ·)) :
    (eraseSplitsZero z₀ w).length = w.count z₀ ∧ ∀ u ∈ eraseSplitsZero z₀ w, u = w.erase z₀ := by
  induction w with
  | nil => simp [eraseSplitsZero]
  | cons z w ih =>
    obtain ⟨hzw, hw'⟩ := List.pairwise_cons.mp hw
    obtain ⟨hlen, hall⟩ := ih hw'
    dsimp only [eraseSplitsZero]
    by_cases hz : z = z₀
    · subst hz
      simp only [↓reduceIte, List.length_append, List.length_singleton, List.length_map,
        List.count_cons_self, List.erase_cons_head]
      refine ⟨by omega, fun u hu ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hu
      rcases hu with rfl | ⟨u', hu', rfl⟩
      · rfl
      · have hu'eq := hall u' hu'
        cases w with
        | nil => simp [eraseSplitsZero] at hu'
        | cons y w₂ =>
          have hyz : y = z := by
            have hle1 : z ≤ y := hzw y List.mem_cons_self
            have hmem_z : z ∈ y :: w₂ := by
              by_contra hnot
              rw [List.count_eq_zero.mpr hnot] at hlen
              rw [List.eq_nil_of_length_eq_zero hlen] at hu'; simp at hu'
            rcases List.mem_cons.mp hmem_z with rfl | hmem2
            · rfl
            · exact le_antisymm ((List.pairwise_cons.mp hw').1 z hmem2) hle1
          subst hyz; rw [hu'eq, List.erase_cons_head]
    · simp only [hz, ↓reduceIte, List.nil_append]
      have hbeq_ne : (z == z₀) = false := by simp [mt Subtype.ext hz]
      refine ⟨by rw [List.length_map, hlen, List.count_cons, hbeq_ne]; simp, fun u hu ↦ ?_⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      rw [hall u' hu', List.erase_cons_tail (by rw [hbeq_ne]; decide)]

private noncomputable def mainZeroTerm (p : ℕ) (hp : 1 ≤ p) (w : List NegIdx) (P : Polynomial K) :
    InducedCentral K θ (PolyZeroMod K) :=
  (-2 * (p : K)) •
    ((eraseSplitsZero (NegModeExp.ofPosNat p hp) w).map fun u ↦ actNegWord θ u
      (⟨X * P⟩ : PolyZeroMod K)).sum

private lemma errorZero_bound :
    ∀ (w : List NegIdx) (p : ℕ) (hp : 1 ≤ p) (P : Polynomial K) (m : NegModeExp),
      m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
        (⁅gen K (p : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ - mainZeroTerm θ p hp w P)).support →
      NegModeExp.wt m + p ≤ wordWt w ∧
        2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
          (⁅gen K (p : ℤ), actNegWord θ w
            (⟨P⟩ : PolyZeroMod K)⁆ - mainZeroTerm θ p hp w P) m).poly).natDegree +
          NegModeExp.deg m ≤ 2 * P.natDegree + w.length
  | [], p, hp, P, m, hm => by
    have h0 : mainZeroTerm θ p hp [] P = 0 := by simp [mainZeroTerm, eraseSplitsZero]
    rw [h0, sub_zero, actNegWord_nil, ← coe_nonnegGen K p, lie_nonneg_includeInducedCentral,
      PolyZeroMod.lie_nonnegGen_of_pos hp, map_zero, map_zero] at hm
    exact absurd hm (Finset.notMem_empty m)
  | z :: w, p, hp, P, m, hm => by
    let s := (-z.1).toNat
    have hs : 1 ≤ s := by dsimp [s]; have := z.2; omega
    have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
    let zp := NegModeExp.ofPosNat p hp
    have hmain_cons : mainZeroTerm θ p hp (z :: w) P =
        (if z = zp then (-2 * (p : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K) else 0) +
          ⁅gen K z.1, mainZeroTerm θ p hp w P⁆ := by
      dsimp [mainZeroTerm, eraseSplitsZero]
      rw [List.map_append, List.sum_append, smul_add, lie_smul, lie_list_sum_poly]
      congr 1
      · by_cases h : z = zp <;> simp [h, zp]
      · congr 2; rw [List.map_map, List.map_map]
        exact List.map_congr_left fun u _ ↦ actNegWord_cons θ z u _
    let A := ⁅⁅gen K (p : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ -
      if z = zp then (-2 * (p : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K) else 0
    let B := ⁅gen K z.1, ⁅gen K (p : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ -
      mainZeroTerm θ p hp w P⁆
    have hAB : ⁅gen K (p : ℤ), actNegWord θ (z :: w) (⟨P⟩ : PolyZeroMod K)⁆ -
        mainZeroTerm θ p hp (z :: w) P = A + B := by
      dsimp only [A, B]; rw [actNegWord_cons, leibniz_lie, hmain_cons, lie_sub]; abel
    have hA : ∀ m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) A).support,
        NegModeExp.wt m' + p ≤ wordWt (z :: w) ∧
          2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) A m').poly).natDegree +
            NegModeExp.deg m' ≤ 2 * P.natDegree + (z :: w).length := by
      intro m' hm'; dsimp [A] at hm' ⊢
      rcases lt_trichotomy s p with hsp | heq_sp | hgt_sp
      · have hne_zp : z ≠ zp := fun heq ↦ by
          have := congrArg Subtype.val heq; rw [hzs, NegModeExp.ofPosNat_def] at this; omega
        have hp' : 1 ≤ p - s := by omega
        have hA_eq : ⁅⁅gen K (p : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ -
            (if z = zp then (-2 * (p : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K) else 0) =
            ((-(s : ℤ) - (p : ℤ) : ℤ) : K) • ⁅gen K ((p - s : ℕ) : ℤ), actNegWord θ w
              (⟨P⟩ : PolyZeroMod K)⁆ := by
          simp only [hne_zp, ↓reduceIte, sub_zero]
          rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie,
            show (p : ℤ) + -(s : ℤ) = ((p - s : ℕ) : ℤ) by omega]
        rw [hA_eq, map_smul] at hm' ⊢
        rw [Finsupp.smul_apply, PolyZeroMod.poly_smul]
        obtain ⟨hwt, hdeg⟩ := wt_deg_lie_pos_actNegWord_poly θ w.length w le_rfl hp' P
          (Finsupp.support_smul hm')
        have hpdeg := natDegree_smul_le ((-(s : ℤ) - (p : ℤ) : ℤ) : K)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
            ⁅gen K ((p - s : ℕ) : ℤ), actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ m').poly)
        rw [wordWt_cons]; omega
      · have hzzp : z = zp := by apply Subtype.ext; rw [hzs, heq_sp, NegModeExp.ofPosNat_def]
        have hA_eq : ⁅⁅gen K (p : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ -
            (if z = zp then (-2 * (p : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K) else 0) =
            (2 * (p : K) * (wordWt w : K) + ((p : K) ^ 3 - (p : K)) / 12 * θ) •
              actNegWord θ w (⟨P⟩ : PolyZeroMod K) := by
          simp only [hzzp, ↓reduceIte]
          rw [show (zp : ℤ) = -(p : ℤ) from NegModeExp.ofPosNat_def p hp,
            lie_gen_neg_gen, add_lie, smul_lie, smul_lie, lie_central_inducedCentral,
            lie_zero_actNegWord, PolyZeroMod.lie_nonnegGen_zero, smul_add, smul_neg, smul_smul,
            smul_smul]
          dsimp only
          push_cast
          rw [← neg_smul, add_smul, show -(-2 * (p : K) * (wordWt w : K)) =
            2 * (p : K) * (wordWt w : K) by ring]; abel
        rw [hA_eq, map_smul] at hm' ⊢
        rw [Finsupp.smul_apply, PolyZeroMod.poly_smul]
        obtain ⟨hwt, hdeg⟩ := wt_deg_actNegWord_poly θ (Finsupp.support_smul hm')
        have hpdeg := natDegree_smul_le
          (2 * (p : K) * (wordWt w : K) + ((p : K) ^ 3 - (p : K)) / 12 * θ)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
            (actNegWord θ w (⟨P⟩ : PolyZeroMod K)) m').poly)
        dsimp only [s] at heq_sp
        rw [wordWt_cons, heq_sp]; omega
      · have hne_zp : z ≠ zp := fun heq ↦ by
          have := congrArg Subtype.val heq; rw [hzs, NegModeExp.ofPosNat_def] at this; omega
        let z' : NegIdx := ⟨(p : ℤ) - s, by omega⟩
        have hA_eq : ⁅⁅gen K (p : ℤ), gen K z.1⁆, actNegWord θ w (⟨P⟩ : PolyZeroMod K)⁆ -
            (if z = zp then (-2 * (p : K)) • actNegWord θ w (⟨X * P⟩ : PolyZeroMod K) else 0) =
            ((-(s : ℤ) - (p : ℤ) : ℤ) : K) • actNegWord θ (z' :: w) (⟨P⟩ : PolyZeroMod K) := by
          simp only [hne_zp, ↓reduceIte, sub_zero]
          rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie,
            show (p : ℤ) + -(s : ℤ) = z'.1 by dsimp [z']; omega, actNegWord_cons]
        rw [hA_eq, map_smul] at hm' ⊢
        rw [Finsupp.smul_apply, PolyZeroMod.poly_smul]
        obtain ⟨hwt, hdeg⟩ := wt_deg_actNegWord_poly θ (Finsupp.support_smul hm')
        have hz' : (-z'.1).toNat = s - p := by dsimp [z']; omega
        have hpdeg := natDegree_smul_le ((-(s : ℤ) - (p : ℤ) : ℤ) : K)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
            (actNegWord θ (z' :: w) (⟨P⟩ : PolyZeroMod K)) m').poly)
        rw [wordWt_cons] at hwt ⊢; simp only [List.length_cons] at hdeg ⊢; omega
    have hB : ∀ m' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support,
        NegModeExp.wt m' + p ≤ wordWt (z :: w) ∧
          2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m').poly).natDegree +
            NegModeExp.deg m' ≤ 2 * P.natDegree + (z :: w).length := by
      intro m' hm'; dsimp only [B] at hm' ⊢
      obtain ⟨m₀, hm₀, hwt₀, hdeg₀⟩ := lie_neg_pbw_poly θ hm'
      obtain ⟨hwt1, hdeg1⟩ := errorZero_bound w p hp P m₀ hm₀
      rw [wordWt_cons]; simp only [List.length_cons]; omega
    rw [hAB, map_add] at hm ⊢
    rw [Finsupp.add_apply, PolyZeroMod.poly_add]
    by_cases hmA : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) A).support
    · obtain ⟨hwA, hdA⟩ := hA m hmA
      by_cases hmB : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support
      · obtain ⟨_, hdB⟩ := hB m hmB
        have hadd := Polynomial.natDegree_add_le
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K) A m).poly)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m).poly)
        exact ⟨hwA, by omega⟩
      · rw [show ((inducedCentralPBWEquiv K θ (PolyZeroMod K) B m).poly) = 0 by
          rw [Finsupp.notMem_support_iff.mp hmB]; rfl, add_zero]
        exact ⟨hwA, hdA⟩
    · have hmB : m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) B).support :=
        (Finset.mem_union.mp (Finsupp.support_add hm)).resolve_left hmA
      rw [show ((inducedCentralPBWEquiv K θ (PolyZeroMod K) A m).poly) = 0 by
        rw [Finsupp.notMem_support_iff.mp hmA]; rfl, zero_add]
      exact hB m hmB

private lemma mainZeroTerm_sortedWord (p : ℕ) (hp : 1 ≤ p) (i : NegModeExp) (P : Polynomial K) :
    mainZeroTerm θ p hp (sortedWord i) P =
      (-(2 * (p : K) * (i (NegModeExp.ofPosNat p hp) : K))) •
        (inducedCentralPBWEquiv K θ (PolyZeroMod K)).symm
          (Finsupp.single (i - Finsupp.single (NegModeExp.ofPosNat p hp) 1) ⟨X * P⟩) := by
  let zp := NegModeExp.ofPosNat p hp
  obtain ⟨hlen, hall⟩ := eraseSplitsZero_of_pairwise (z₀ := zp) (pairwise_sortedWord i)
  by_cases hiz : i zp = 0
  · have hnil : eraseSplitsZero zp (sortedWord i) = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans (by rw [count_sortedWord, hiz]))
    simp [mainZeroTerm, zp, hnil, hiz]
  · have hmap : (eraseSplitsZero zp (sortedWord i)).map (fun u ↦ actNegWord θ u
    (⟨X * P⟩ : PolyZeroMod K)) =
        List.replicate (i zp)
          ((inducedCentralPBWEquiv K θ (PolyZeroMod K)).symm
            (Finsupp.single (i - Finsupp.single zp 1) ⟨X * P⟩)) := by
      refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, hlen, count_sortedWord], ?_⟩
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [hall u hu, actNegWord_erase_sortedWord]
    dsimp only [mainZeroTerm]
    rw [hmap, List.sum_replicate, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1; ring


private lemma exists_lie_gen_pos_smaller_maxWt (z : InducedCentral K θ (PolyZeroMod K))
    (hz_ne : z ≠ 0)
    (hW0 : (inducedCentralPBWEquiv K θ (PolyZeroMod K) z).support.sup NegModeExp.wt ≠ 0) :
    ∃ p : ℕ, 1 ≤ p ∧ ⁅gen K (p : ℤ), z⁆ ≠ 0 ∧
      (inducedCentralPBWEquiv K θ (PolyZeroMod K) ⁅gen K (p : ℤ), z⁆).support.sup NegModeExp.wt <
        (inducedCentralPBWEquiv K θ (PolyZeroMod K) z).support.sup NegModeExp.wt := by
  classical
  let fz := inducedCentralPBWEquiv K θ (PolyZeroMod K) z
  let W := fz.support.sup NegModeExp.wt
  have hfz_ne : fz.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hz_ne ((inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective (h0.trans (map_zero _).symm))
  obtain ⟨i_max, hi_max_mem, hi_max_wt⟩ := Finset.exists_mem_eq_sup fz.support hfz_ne NegModeExp.wt
  let SW := fz.support.filter fun i ↦ NegModeExp.wt i = W
  have hSW_ne : SW.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_mem, hi_max_wt.symm⟩⟩
  obtain ⟨j, hjSW, hj_max⟩ := SW.exists_max_image
    (fun i ↦ 2 * (fz i).poly.natDegree + NegModeExp.deg i) hSW_ne
  obtain ⟨hj_supp, hj_wt⟩ := Finset.mem_filter.mp hjSW
  have hj_ne : j ≠ 0 := fun h0 ↦ hW0 (hj_wt.symm.trans (by rw [h0, NegModeExp.wt_zero]))
  let p := NegModeExp.minPosMode j hj_ne
  have hp : 1 ≤ p := NegModeExp.one_le_minPosMode hj_ne
  let zp := NegModeExp.ofPosNat p hp
  have hjzp : j zp ≠ 0 := NegModeExp.apply_ofPosNat_minPosMode_ne_zero hj_ne
  let j' := j - Finsupp.single zp 1
  have hsplit_j : j = j' + Finsupp.single zp 1 := by
    refine Finsupp.ext fun y ↦ ?_
    change j y = (j - Finsupp.single zp 1 : NegModeExp) y + Finsupp.single zp 1 y
    rw [Finsupp.tsub_apply]
    by_cases hy : y = zp <;> [ (subst hy; rw [Finsupp.single_eq_same]; omega);
      (rw [Finsupp.single_eq_of_ne hy]; omega) ]
  have hzp_nat : (-zp.1).toNat = p := by dsimp [zp]; rw [NegModeExp.ofPosNat_def]; omega
  have hwt_j' : NegModeExp.wt j' + p = W := by
    rw [← hj_wt]; conv_rhs => rw [hsplit_j]
    rw [NegModeExp.wt_add, NegModeExp.wt_single, one_mul, hzp_nat]
  have hdeg_j' : NegModeExp.deg j' + 1 = NegModeExp.deg j := by
    conv_rhs => rw [hsplit_j]; rw [NegModeExp.deg_add, NegModeExp.deg_single]
  have hz_sum : z = ∑ i ∈ fz.support, actNegWord θ (sortedWord i)
    (⟨(fz i).poly⟩ : PolyZeroMod K) := by
    apply (inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective
    rw [map_sum]; simp only [actNegWord_sortedWord, LinearEquiv.apply_symm_apply]
    refine (Finsupp.sum_single fz).symm.trans (Finset.sum_congr rfl fun i _ ↦ rfl)
  let z' := ⁅gen K (p : ℤ), z⁆
  have hall_wt : ∀ m ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) z').support,
      NegModeExp.wt m < W := by
    intro m hm; dsimp [z'] at hm
    rw [hz_sum, lie_sum, map_sum, Finsupp.mem_support_iff, ← Finsupp.lapply_apply (R := K) m,
      map_sum] at hm
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finsupp.lapply_apply] at hne
    obtain ⟨hwt, -⟩ := wt_deg_lie_pos_actNegWord_poly θ (sortedWord i).length (sortedWord i)
      le_rfl hp (fz i).poly (Finsupp.mem_support_iff.mpr hne)
    have hi_le : NegModeExp.wt i ≤ W := Finset.le_sup hi
    rw [wordWt_sortedWord] at hwt; omega
  let dj := (fz j).poly.natDegree
  have hother_coeff : ∀ i ∈ fz.support, i ≠ j →
      coeff ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
        ⁅gen K (p : ℤ), actNegWord θ (sortedWord i)
          (⟨(fz i).poly⟩ : PolyZeroMod K)⁆ j').poly) (dj + 1) = 0 := by
    intro i hi hij
    by_cases hmem : j' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K)
        ⁅gen K (p : ℤ), actNegWord θ (sortedWord i) (⟨(fz i).poly⟩ : PolyZeroMod K)⁆).support
    · obtain ⟨hwt_i, _⟩ := wt_deg_lie_pos_actNegWord_poly θ (sortedWord i).length (sortedWord i)
        le_rfl hp (fz i).poly hmem
      rw [wordWt_sortedWord] at hwt_i
      have hi_le : NegModeExp.wt i ≤ W := Finset.le_sup hi
      have hi_bound := hj_max i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      have hmain_i_zero : (inducedCentralPBWEquiv K θ (PolyZeroMod K)
          (mainZeroTerm θ p hp (sortedWord i) (fz i).poly) j').poly = 0 := by
        rw [mainZeroTerm_sortedWord]
        by_cases hizp : i zp = 0
        · simp [zp, hizp]
        · rw [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, PolyZeroMod.poly_smul]
          have hne_j' : j' ≠ i - Finsupp.single zp 1 := fun heq ↦ hij (by
            ext y
            have hy_eq := DFunLike.congr_fun heq y
            change j' y = (i - Finsupp.single zp 1 : NegModeExp) y at hy_eq
            dsimp only [j'] at hy_eq; rw [Finsupp.tsub_apply, Finsupp.tsub_apply] at hy_eq
            by_cases hy : y = zp <;> [ (subst hy; rw [Finsupp.single_eq_same] at hy_eq; omega);
              (rw [Finsupp.single_eq_of_ne hy] at hy_eq; omega) ])
          rw [Finsupp.single_eq_of_ne hne_j', PolyZeroMod.poly_zero, smul_zero]
      let err_i := ⁅gen K (p : ℤ), actNegWord θ (sortedWord i) (⟨(fz i).poly⟩ : PolyZeroMod K)⁆ -
        mainZeroTerm θ p hp (sortedWord i) (fz i).poly
      have hsp : ⁅gen K (p : ℤ), actNegWord θ (sortedWord i) (⟨(fz i).poly⟩ : PolyZeroMod K)⁆ =
          mainZeroTerm θ p hp (sortedWord i) (fz i).poly + err_i := (add_sub_cancel _ _).symm
      rw [hsp, LinearEquiv.map_add, Finsupp.add_apply, PolyZeroMod.poly_add, hmain_i_zero,
        zero_add]
      by_cases herr_mem : j' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) err_i).support
      · obtain ⟨_, herr_deg⟩ := errorZero_bound θ (sortedWord i) p hp (fz i).poly j' herr_mem
        rw [length_sortedWord] at herr_deg
        have hlt_d : ((inducedCentralPBWEquiv K θ (PolyZeroMod K) err_i) j').poly.natDegree <
            dj + 1 := by
          have h1 : 2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) err_i) j').poly.natDegree +
              NegModeExp.deg j' ≤ 2 * (fz i).poly.natDegree + NegModeExp.deg i := herr_deg
          dsimp only [dj] at *; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_d
      · rw [Finsupp.notMem_support_iff.mp herr_mem, PolyZeroMod.poly_zero, Polynomial.coeff_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem, PolyZeroMod.poly_zero, Polynomial.coeff_zero]
  have hj_coeff : coeff ((inducedCentralPBWEquiv K θ (PolyZeroMod K)
      ⁅gen K (p : ℤ), actNegWord θ (sortedWord j)
        (⟨(fz j).poly⟩ : PolyZeroMod K)⁆ j').poly) (dj + 1) ≠ 0 := by
    let err_j := ⁅gen K (p : ℤ), actNegWord θ (sortedWord j) (⟨(fz j).poly⟩ : PolyZeroMod K)⁆ -
      mainZeroTerm θ p hp (sortedWord j) (fz j).poly
    have herr_coeff : coeff ((inducedCentralPBWEquiv K θ (PolyZeroMod K) err_j j').poly)
        (dj + 1) = 0 := by
      by_cases herr_mem : j' ∈ (inducedCentralPBWEquiv K θ (PolyZeroMod K) err_j).support
      · obtain ⟨_, herr_deg⟩ := errorZero_bound θ (sortedWord j) p hp (fz j).poly j' herr_mem
        rw [length_sortedWord] at herr_deg
        have hlt_d : ((inducedCentralPBWEquiv K θ (PolyZeroMod K) err_j) j').poly.natDegree <
            dj + 1 := by
          have h1 : 2 * ((inducedCentralPBWEquiv K θ (PolyZeroMod K) err_j) j').poly.natDegree +
              NegModeExp.deg j' ≤ 2 * (fz j).poly.natDegree + NegModeExp.deg j := herr_deg
          dsimp only [dj] at *; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_d
      · rw [Finsupp.notMem_support_iff.mp herr_mem, PolyZeroMod.poly_zero, Polynomial.coeff_zero]
    have hsp : ⁅gen K (p : ℤ), actNegWord θ (sortedWord j) (⟨(fz j).poly⟩ : PolyZeroMod K)⁆ =
        mainZeroTerm θ p hp (sortedWord j) (fz j).poly + err_j := (add_sub_cancel _ _).symm
    rw [hsp, LinearEquiv.map_add, Finsupp.add_apply, PolyZeroMod.poly_add,
      Polynomial.coeff_add, herr_coeff,
      add_zero, mainZeroTerm_sortedWord, map_smul, LinearEquiv.apply_symm_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, PolyZeroMod.poly_smul,
      AddMonoidAlgebra.coeff_smul_apply, coeff_X_mul, smul_eq_mul]
    have hsc_ne : -(2 * (p : K) * (j zp : K)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        (Nat.cast_ne_zero.mpr hjzp))
    exact mul_ne_zero hsc_ne (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦
      Finsupp.mem_support_iff.mp hj_supp (PolyZeroMod.ext h0))
  have hz'_ne : z' ≠ 0 := fun hz'0 ↦ by
    let evL := (Polynomial.lcoeff K (dj + 1)).comp ((PolyZeroMod.equiv K).toLinearMap.comp
      ((Finsupp.lapply (R := K) j').comp (inducedCentralPBWEquiv K θ (PolyZeroMod K)).toLinearMap))
    have hsum_c : evL z' = evL ⁅gen K (p : ℤ),
        actNegWord θ (sortedWord j) (⟨(fz j).poly⟩ : PolyZeroMod K)⁆ := by
      dsimp only [z']; rw [hz_sum, lie_sum, map_sum, Finset.sum_eq_single j]
      · exact fun i hi hij ↦ hother_coeff i hi hij
      · exact fun hnot ↦ absurd hj_supp hnot
    rw [hz'0, map_zero] at hsum_c
    exact hj_coeff hsum_c.symm
  refine ⟨p, hp, hz'_ne, ?_⟩
  have hne' : (inducedCentralPBWEquiv K θ (PolyZeroMod K) z').support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hz'_ne ((inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective (h0.trans (map_zero _).symm))
  obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup _ hne' NegModeExp.wt
  rw [hm_sup]; exact hall_wt m hm_mem

private lemma exists_poly_mem_of_ne_bot
    {M : LieSubmodule K (VirasoroAlgebra K) (InducedCentral K θ (PolyZeroMod K))} (hM : M ≠ ⊥) :
    ∃ P : Polynomial K, P ≠ 0 ∧ includeInducedCentral K θ (PolyZeroMod K) ⟨P⟩ ∈ M := by
  classical
  let maxWt (z : InducedCentral K θ (PolyZeroMod K)) : ℕ :=
    (inducedCentralPBWEquiv K θ (PolyZeroMod K) z).support.sup NegModeExp.wt
  obtain ⟨z₀, hz₀M, hz₀_ne⟩ : ∃ z ∈ M, z ≠ 0 := by
    by_contra hall
    exact hM ((LieSubmodule.eq_bot_iff M).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
      hall ⟨z, hz, hne⟩)
  let Pred : ℕ → Prop := fun W ↦ ∃ z ∈ M, z ≠ 0 ∧ maxWt z = W
  have hP₀ : ∃ W, Pred W := ⟨_, z₀, hz₀M, hz₀_ne, rfl⟩
  let W := Nat.find hP₀
  obtain ⟨z, hzM, hz_ne, hW_eq⟩ := Nat.find_spec hP₀
  let fz := inducedCentralPBWEquiv K θ (PolyZeroMod K) z
  have hfz_ne : fz.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hz_ne ((inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective (h0.trans (map_zero _).symm))
  by_cases hW0 : W = 0
  · have hmax0 : maxWt z = 0 := hW_eq.trans hW0
    have hsupp0 : fz.support ⊆ {0} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      have hle : NegModeExp.wt i ≤ maxWt z := Finset.le_sup hi
      rw [hmax0] at hle
      exact NegModeExp.wt_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    have h0_mem : 0 ∈ fz.support := by
      obtain ⟨i, hi⟩ := hfz_ne; rwa [Finset.mem_singleton.mp (hsupp0 hi)] at hi
    have hz_eq : z = includeInducedCentral K θ (PolyZeroMod K) (fz 0) := by
      apply (inducedCentralPBWEquiv K θ (PolyZeroMod K)).injective
      rw [inducedCentralPBWEquiv_include]
      refine Finsupp.ext fun i ↦ ?_
      by_cases hi0 : i = 0
      · subst hi0; change fz 0 = Finsupp.single 0 (fz 0) 0; simp
      · rw [Finsupp.single_eq_of_ne hi0]
        exact Classical.not_not.mp fun hne ↦
          hi0 (Finset.mem_singleton.mp (hsupp0 (Finsupp.mem_support_iff.mpr hne)))
    refine ⟨(fz 0).poly, fun hp0 ↦ Finsupp.mem_support_iff.mp h0_mem (PolyZeroMod.ext hp0), ?_⟩
    have hinc : fz 0 = ⟨(fz 0).poly⟩ := PolyZeroMod.ext rfl
    rw [← hinc, ← hz_eq]; exact hzM
  · have hmax_ne : maxWt z ≠ 0 := fun h0 ↦ hW0 (hW_eq.symm.trans h0)
    obtain ⟨p, _, hz'_ne, hlt⟩ := exists_lie_gen_pos_smaller_maxWt θ z hz_ne hmax_ne
    have hz'_M : ⁅gen K (p : ℤ), z⁆ ∈ M := M.lie_mem hzM
    have hmin : W ≤ maxWt ⁅gen K (p : ℤ), z⁆ := Nat.find_min' hP₀ ⟨_, hz'_M, hz'_ne, rfl⟩
    have hlt' : maxWt ⁅gen K (p : ℤ), z⁆ < W := lt_of_lt_of_eq hlt hW_eq
    exact absurd hmin (not_le_of_gt hlt')

/-- `InducedCentral K θ (PolyZeroMod K)` is never irreducible over `VirasoroAlgebra K`, since
evaluation `P(X) ↦ P(0)` onto `VermaModule K 0 θ` has nontrivial proper kernel. -/
private lemma not_isIrreducible_inducedCentral_polyZeroMod :
    ¬ LieModule.IsIrreducible K (VirasoroAlgebra K) (InducedCentral K θ (PolyZeroMod K)) := by
  intro hirr
  let eval0 : PolyZeroMod K →ₗ[K] VermaModule K 0 θ :=
    { toFun a := includeInducedCentral K θ (HighestWeightChar K 0) ⟨a.poly.eval 0⟩
      map_add' a b := by
        change includeInducedCentral K θ (HighestWeightChar K 0) ⟨(a.poly + b.poly).eval 0⟩ = _
        rw [Polynomial.eval_add, ← map_add]; rfl
      map_smul' r a := by
        change includeInducedCentral K θ (HighestWeightChar K 0) ⟨(r • a.poly).eval 0⟩ = _
        rw [Polynomial.eval_smul, smul_eq_mul, ← map_smul]; rfl }
  let π := inducedCentralLift K
    (lie_central_inducedCentral (K := K) (θ := θ) (N := HighestWeightChar K 0)) eval0 fun x a ↦ by
      change includeInducedCentral K θ (HighestWeightChar K 0)
        ⟨((x.1.toFinsupp (some 0) • X) * a.poly).eval 0⟩ =
        ⁅(x : VirasoroAlgebra K), includeInducedCentral K θ (HighestWeightChar K 0) ⟨a.poly.eval 0⟩⁆
      refine Eq.trans ?_ (lie_nonneg_includeInducedCentral (K := K) (θ := θ) x
        (⟨a.poly.eval 0⟩ : HighestWeightChar K 0)).symm
      congr 1; apply HighestWeightChar.ext
      change Polynomial.eval 0 ((x.1.toFinsupp (some 0) • X) * a.poly) =
        (x.1.toFinsupp (some 0) * 0) * Polynomial.eval 0 a.poly
      simp
  have hker_ne_top : π.ker ≠ ⊤ := fun htop ↦ vermaGen_ne_zero K 0 θ (by
    have hmem : includeInducedCentral K θ (PolyZeroMod K) ⟨1⟩ ∈ π.ker := htop ▸ trivial
    rw [LieModuleHom.mem_ker] at hmem; dsimp only [π] at hmem
    rw [inducedCentralLift_include] at hmem
    change includeInducedCentral K θ (HighestWeightChar K 0) ⟨(1 : Polynomial K).eval 0⟩ = 0 at hmem
    rw [Polynomial.eval_one, ← vermaGen_def] at hmem; exact hmem)
  have hker_ne_bot : π.ker ≠ ⊥ := fun hbot ↦ by
    have hmem : includeInducedCentral K θ (PolyZeroMod K) ⟨X⟩ ∈ π.ker := by
      rw [LieModuleHom.mem_ker]; dsimp only [π]; rw [inducedCentralLift_include]
      change includeInducedCentral K θ (HighestWeightChar K 0) ⟨(X : Polynomial K).eval 0⟩ = 0
      rw [Polynomial.eval_X]; exact map_zero _
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have hX0 := congrArg PolyZeroMod.poly (includeInducedCentral_injective θ
      (hmem.trans (map_zero _).symm))
    exact Polynomial.X_ne_zero hX0
  rcases (@IsSimpleOrder.eq_bot_or_eq_top _ _ _ hirr π.ker) with h | h
  · exact hker_ne_bot h
  · exact hker_ne_top h

end PolyDescent

/-- **Zero-mode polynomial annihilation on `posTailSubalgebra K 0`-invariants**:
for any irreducible `VirasoroAlgebra K`-module `L` of central charge `θ : K` over `[Field K]
[CharZero K]` and any nonzero vector `v₀ : L` satisfying `⁅gen K i, v₀⁆ = 0` for all `i ≥ 1`, there
exists a nonzero polynomial `P : Polynomial K` annihilating `v₀` via `gen K 0`. -/
theorem exists_poly_zero_mode_annihilator {K : Type*} [Field K] [CharZero K] {θ : K}
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    (hθ : ∀ m : L, ⁅central K, m⁆ = θ • m) {v₀ : L} (hv₀ : v₀ ≠ 0)
    (hann : ∀ i : ℕ, 1 ≤ i → ⁅gen K (i : ℤ), v₀⁆ = 0) :
    ∃ P : Polynomial K, P ≠ 0 ∧
      aeval (LieModule.toEnd K (VirasoroAlgebra K) L (gen K 0)) P v₀ = 0 := by
  let actL0 := LieModule.toEnd K (VirasoroAlgebra K) L (gen K 0)
  have hann_pow : ∀ (d i : ℕ), 1 ≤ i → ⁅gen K (i : ℤ), (actL0 ^ d) v₀⁆ = 0 := by
    intro d
    induction d with
    | zero => intro i hi; simpa [one_apply_eq_self] using hann i hi
    | succ d ih =>
      intro i hi
      rw [pow_succ', mul_apply_eq_comp]
      change ⁅gen K (i : ℤ), ⁅gen K 0, (actL0 ^ d) v₀⁆⁆ = 0
      rw [leibniz_lie, lie_gen_gen_of_add_ne_zero (by omega), add_zero, smul_lie,
        ih i hi, smul_zero, lie_zero, add_zero]
  have hann_poly : ∀ (P : Polynomial K) (i : ℕ), 1 ≤ i →
      ⁅gen K (i : ℤ), aeval actL0 P v₀⁆ = 0 := fun P i hi ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, lie_add, hp, hq, add_zero]
    | monomial d r =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, lie_smul,
        hann_pow d i hi, smul_zero]
  let fPoly : PolyZeroMod K →ₗ[K] L :=
    { toFun a := aeval actL0 a.poly v₀
      map_add' a b := by change aeval actL0 (a.poly + b.poly) v₀ = _; rw [map_add]; rfl
      map_smul' r a := by
        change aeval actL0 (r • a.poly) v₀ = r • aeval actL0 a.poly v₀
        rw [AlgHom.map_smul_of_tower, LinearMap.smul_apply] }
  have hf_lie : ∀ (x : nonnegSubalgebra K) (a : PolyZeroMod K),
      fPoly ⁅x, a⁆ = ⁅(x : VirasoroAlgebra K), fPoly a⁆ := fun x a ↦ by
    have hx : x.1 ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}) := by
      rw [← nonnegSubalgebra_def]; exact x.2
    change aeval actL0 ((x.1.toFinsupp (some 0) • X) * a.poly) v₀ = ⁅x.1, aeval actL0 a.poly v₀⁆
    rw [Algebra.smul_mul_assoc, AlgHom.map_smul_of_tower, map_mul, Polynomial.aeval_X,
      LinearMap.smul_apply, mul_apply_eq_comp]
    change x.1.toFinsupp (some 0) • ⁅gen K 0, aeval actL0 a.poly v₀⁆ = ⁅x.1, aeval actL0 a.poly v₀⁆
    refine Submodule.span_induction ?_ (by simp)
      (fun u w _ _ hu hw ↦ by rw [toFinsupp_add, Finsupp.add_apply, add_smul, add_lie, hu, hw])
      (fun r u _ hu ↦ by rw [toFinsupp_smul, Finsupp.smul_apply, smul_assoc, smul_lie, hu]) hx
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [basis_some]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hipos : 1 ≤ i.toNat := by omega
      have hieq : (i.toNat : ℤ) = i := by omega
      rw [toFinsupp_gen, Finsupp.single_eq_of_ne (by intro hc; injection hc; omega), zero_smul,
        ← hieq, hann_poly a.poly i.toNat hipos]
  let Φ := inducedCentralLift K hθ fPoly hf_lie
  have hΦ_one : Φ (includeInducedCentral K θ (PolyZeroMod K) ⟨1⟩) = v₀ := by
    rw [inducedCentralLift_include]; dsimp [fPoly]; rw [map_one, one_apply_eq_self]
  have hrange_ne_bot : Φ.range ≠ ⊥ := fun hbot ↦ hv₀ (by
    have hmem : v₀ ∈ Φ.range := ⟨_, hΦ_one⟩
    rwa [hbot, LieSubmodule.mem_bot] at hmem)
  have hrange_top : Φ.range = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top Φ.range).resolve_left hrange_ne_bot
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    have hy : y ∈ Φ.range := by rw [hrange_top]; trivial
    exact hy
  have hker_ne_bot : Φ.ker ≠ ⊥ := fun hbot ↦ by
    have hΦ_inj : Function.Injective Φ := fun a b hab ↦ sub_eq_zero.mp (by
      have hm : a - b ∈ Φ.ker := LieModuleHom.mem_ker.mpr (by rw [map_sub, hab, sub_self])
      rwa [hbot, LieSubmodule.mem_bot] at hm)
    refine not_isIrreducible_inducedCentral_polyZeroMod θ (LieModule.IsIrreducible.mk fun P hP ↦ ?_)
    have hmap_ne : P.map Φ ≠ ⊥ := fun hb ↦ by
      obtain ⟨z, hzP, hz_ne⟩ : ∃ z ∈ P, z ≠ 0 := by
        by_contra hall
        exact hP ((LieSubmodule.eq_bot_iff P).mpr fun w hw ↦ Classical.not_not.mp fun hne ↦
          hall ⟨w, hw, hne⟩)
      have hm : Φ z ∈ P.map Φ := ⟨z, hzP, rfl⟩
      rw [hb, LieSubmodule.mem_bot] at hm
      exact hz_ne (hΦ_inj (hm.trans Φ.map_zero.symm))
    have hmap_top : P.map Φ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
    ext z; simp only [LieSubmodule.mem_top, iff_true]
    have hez : Φ z ∈ P.map Φ := by rw [hmap_top]; trivial
    obtain ⟨w, hwP, hw_eq⟩ := hez
    change Φ w = Φ z at hw_eq
    exact (hΦ_inj hw_eq) ▸ hwP
  obtain ⟨P, hP_ne, hP_mem⟩ := exists_poly_mem_of_ne_bot θ hker_ne_bot
  rw [LieModuleHom.mem_ker] at hP_mem; dsimp [Φ] at hP_mem
  rw [inducedCentralLift_include] at hP_mem
  exact ⟨P, hP_ne, hP_mem⟩

/-- **Positive-Mode Annihilation Highest-Weight Theorem**:
Over an uncountable algebraically closed field `K` of characteristic zero, every irreducible
`VirasoroAlgebra K`-module `L` admitting a nonzero vector annihilated by `posTailSubalgebra K 0`
(`l_i v₀ = 0` for all `i ≥ 1`) is a simple highest-weight module `L(h, c)`. -/
theorem isSimpleHighestWeightModule_of_posTail_zero_annihilator
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    {v₀ : L} (hv₀ : v₀ ≠ 0) (hann : ∀ i : ℕ, 1 ≤ i → ⁅gen K (i : ℤ), v₀⁆ = 0) :
    IsSimpleHighestWeightModule K L := by
  obtain ⟨θ, hθ, -⟩ := existsUnique_central_lie_eq_smul_of_isIrreducible (K := K) (M := L)
  obtain ⟨P, hP_ne, hP_ann⟩ := exists_poly_zero_mode_annihilator hθ hv₀ hann
  let actL0 := LieModule.toEnd K (VirasoroAlgebra K) L (gen K 0)
  have hann_pow : ∀ (d i : ℕ), 1 ≤ i → ⁅gen K (i : ℤ), (actL0 ^ d) v₀⁆ = 0 := by
    intro d
    induction d with
    | zero => intro i hi; simpa [one_apply_eq_self] using hann i hi
    | succ d ih =>
      intro i hi
      rw [pow_succ', mul_apply_eq_comp]
      change ⁅gen K (i : ℤ), ⁅gen K 0, (actL0 ^ d) v₀⁆⁆ = 0
      rw [leibniz_lie, lie_gen_gen_of_add_ne_zero (by omega), add_zero, smul_lie,
        ih i hi, smul_zero, lie_zero, add_zero]
  let V : Submodule K L := Submodule.span K (Set.range fun Q : Polynomial K ↦ aeval actL0 Q v₀)
  let S : Submodule K L :=
    Submodule.span K (Set.range fun d : Fin (P.natDegree + 1) ↦ (actL0 ^ d.1) v₀)
  have _ : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range _)
  have hQ_mem_S : ∀ (D : ℕ) (Q : Polynomial K), Q.natDegree ≤ D → aeval actL0 Q v₀ ∈ S := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ihD =>
      intro Q hQD
      by_cases hQP : Q = 0 ∨ Q.natDegree < P.natDegree
      · rcases hQP with rfl | hlt
        · rw [map_zero, LinearMap.zero_apply]; exact S.zero_mem
        · rw [Q.as_sum_range_C_mul_X_pow, map_sum, LinearMap.sum_apply]
          refine S.sum_mem fun d hd ↦ ?_
          rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
          have hd_lt : d < P.natDegree + 1 := by have := Finset.mem_range.mp hd; omega
          exact S.smul_mem _ (Submodule.subset_span ⟨⟨d, hd_lt⟩, rfl⟩)
      · push Not at hQP
        obtain ⟨hQ_ne, hPQ⟩ := hQP
        let c : K := Q.leadingCoeff * P.leadingCoeff⁻¹
        let shift : Polynomial K := Polynomial.C c * X ^ (Q.natDegree - P.natDegree) * P
        have hc_ne : c ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
        have hCX_ne : Polynomial.C c * X ^ (Q.natDegree - P.natDegree) ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
        have hshift_deg : shift.natDegree = Q.natDegree := by
          dsimp only [shift]
          rw [Polynomial.natDegree_mul hCX_ne hP_ne, Polynomial.natDegree_C_mul hc_ne,
            Polynomial.natDegree_X_pow]
          omega
        have hshift_lead : shift.leadingCoeff = Q.leadingCoeff := by
          dsimp only [shift, c]
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Polynomial.leadingCoeff_X_pow, mul_one, mul_assoc,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP_ne), mul_one]
        have hsub_deg : (Q - shift).natDegree < Q.natDegree := by
          by_cases hsub0 : Q - shift = 0
          · rw [hsub0, Polynomial.natDegree_zero]
            by_contra h0
            have hQd0 : Q.natDegree = 0 := by omega
            have hPd0 : P.natDegree = 0 := by omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hPd0] at hP_ann hP_ne
            have hPc : coeff P 0 ≠ 0 := fun hz ↦ hP_ne <|
              AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun n ↦ by
                rcases n with _ | n <;> simp [hz]
            rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
              one_apply_eq_self] at hP_ann
            exact hv₀ ((smul_eq_zero.mp hP_ann).resolve_left hPc)
          · have hpos_q : 1 ≤ Q.natDegree := by
              by_contra h0
              have hQd0 : Q.natDegree = 0 := by omega
              have hPd0 : P.natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero hPd0] at hP_ann hP_ne
              have hPc : coeff P 0 ≠ 0 := fun hz ↦ hP_ne <|
                AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun n ↦ by
                  rcases n with _ | n <;> simp [hz]
              rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
                one_apply_eq_self] at hP_ann
              exact hv₀ ((smul_eq_zero.mp hP_ann).resolve_left hPc)
            refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
              (by omega : Q.natDegree - 1 < Q.natDegree)
            rw [Polynomial.coeff_sub]
            by_cases hkq : k = Q.natDegree
            · subst hkq
              have hc1 : coeff Q Q.natDegree = Q.leadingCoeff := rfl
              have hc2 : coeff shift Q.natDegree = shift.leadingCoeff := by
                conv_lhs => rw [← hshift_deg]
                rfl
              rw [hc1, hc2, hshift_lead, sub_self]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        have hshift_ann : aeval actL0 shift v₀ = 0 := by
          dsimp only [shift]
          rw [map_mul, mul_apply_eq_comp, hP_ann, map_zero]
        have hQ_eq : aeval actL0 Q v₀ = aeval actL0 (Q - shift) v₀ := by
          rw [map_sub, LinearMap.sub_apply, hshift_ann, sub_zero]
        rw [hQ_eq]
        exact ihD (Q - shift).natDegree (lt_of_lt_of_le hsub_deg hQD) (Q - shift) le_rfl
  have hV_le_S : V ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨Q, rfl⟩; exact hQ_mem_S Q.natDegree Q le_rfl
  have _ : Module.Finite K V :=
    Module.Finite.of_injective (Submodule.inclusion hV_le_S) (Submodule.inclusion_injective hV_le_S)
  have hv₀_V : v₀ ∈ V := Submodule.subset_span ⟨1, by dsimp only; rw [map_one, one_apply_eq_self]⟩
  have hV_inv : ∀ w ∈ V, actL0 w ∈ V := by
    refine fun w hw ↦ Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact V.add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact V.smul_mem r ha) hw
    rintro _ ⟨Q, rfl⟩
    have hXQ : actL0 (aeval actL0 Q v₀) = aeval actL0 (X * Q) v₀ := by
      rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp]
    rw [hXQ]; exact Submodule.subset_span ⟨X * Q, rfl⟩
  have _ : Nontrivial V := ⟨⟨⟨v₀, hv₀_V⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
  let actV : Module.End K V := actL0.restrict hV_inv
  obtain ⟨h, hh_eig⟩ := Module.End.exists_eigenvalue actV
  obtain ⟨⟨v, hvV⟩, hv_eig⟩ := hh_eig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
  have hh_v : ⁅gen K 0, v⁆ = h • v :=
    congrArg Subtype.val (Module.End.HasEigenvector.apply_eq_smul hv_eig)
  have hann_V : ∀ w ∈ V, ∀ i : ℕ, 1 ≤ i → ⁅gen K (i : ℤ), w⁆ = 0 := by
    intro w hw i hi
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [lie_smul, ha, smul_zero]) hw
    rintro _ ⟨Q, rfl⟩
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      change ⁅gen K (i : ℤ), aeval actL0 (p + q) v₀⁆ = 0
      rw [map_add, LinearMap.add_apply, lie_add, hp, hq, add_zero]
    | monomial d r =>
      change ⁅gen K (i : ℤ), aeval actL0 (Polynomial.monomial d r) v₀⁆ = 0
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, lie_smul, hann_pow d i hi, smul_zero]
  rw [isSimpleHighestWeightModule_iff]
  exact ⟨h, θ, v, hv_ne, hθ v, hh_v, fun i hi ↦ hann_V v hvV i hi⟩

end PosTailZeroCharacterization

end VirasoroAlgebra
