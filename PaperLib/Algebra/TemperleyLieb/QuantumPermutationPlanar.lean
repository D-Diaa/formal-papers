module

public import PaperLib.Algebra.TemperleyLieb.SpinPlanarAlgebra
public import PaperLib.Analysis.CStarAlgebra.MagicUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Algebra.Group.Subgroup.Defs

import PaperLib.Algebra.TemperleyLieb.SpinPlanarReconstruction
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fintype.BigOperators

/-!
# Quantum Permutation Coactions and Spin Planar Algebra Duality

T. Banica's Tannakian correspondence between quantum permutation groups (Wang magic unitaries) and
planar $*$-subalgebras of V. F. R. Jones's spin planar algebra $\mathcal{S}_N$:

1. **Tensor-power coactions and Frobenius shift invariance**:
   - Tensor-power coaction `spinCoaction` and fixed-point subspaces `spinCoactionFixedSubmodule`.
   - Complete closure `spinCoactionPlanarSubalgebra` under units, box juxtaposition, `spinStar`,
     cyclic rotation (proved algebraically via the magic-unitary Frobenius shift identity over any
     unital `StarRing` $\mathbb{C}$-algebra), extensions, and contractions.
2. **Converse criterion, classical permutation groups, $2$-box symmetry, and reconstruction**:
   - Converse magic-unitary criterion `isMagicUnitary_iff_spinUnit_and_diagContract` from $2$-box
     unit invariance and $L_{2,1}(E_1)$ intertwining.
   - Classical subgroup realization `classicalPermMagicUnitary` and
     `spinCoactionFixedSubmodule_classicalPermMagicUnitary`.
   - $2$-box Frobenius commutation `spin2Box_mem_spinCoactionFixedSubmodule_iff`, generated
     subalgebra `spinPlanarGeneratedBy2Box`, universal property `spinPlanarGeneratedBy2Box_le_iff`,
     and Banica's Tannakian reconstruction theorem `banica_spinPlanarSubalgebra_realization`.

## Main declarations

* `PlanarAlgebra.magicWord`, `PlanarAlgebra.spinCoaction`,
  `PlanarAlgebra.spinCoactionFixedSubmodule`, `PlanarAlgebra.spinCoactionPlanarSubalgebra`
* `PlanarAlgebra.isMagicUnitary_iff_spinUnit_and_diagContract`
* `PlanarAlgebra.classicalPermMagicUnitary`,
  `PlanarAlgebra.isMagicUnitary_classicalPermMagicUnitary`,
  `PlanarAlgebra.spinCoactionFixedSubmodule_classicalPermMagicUnitary`
* `PlanarAlgebra.spin2Box`, `PlanarAlgebra.spin2Box_mem_spinCoactionFixedSubmodule_iff`,
  `PlanarAlgebra.spinPlanarGeneratedBy2Box`, `PlanarAlgebra.spinPlanarGeneratedBy2Box_le_iff`
* `PlanarAlgebra.banica_spinPlanarSubalgebra_realization`
-/

public section

open Finset PaperLib.PlanarAlgebra
open scoped InnerProductSpace

namespace PlanarAlgebra

section QuantumPermutationSpinDuality

private theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp [h]

/-- Product $u_{j_0 i_0} u_{j_1 i_1} \cdots u_{j_{k-1} i_{k-1}} \in A$ along spin tuples `j, i`. -/
def magicWord {N : ℕ} {A : Type*} [Semiring A] (u : Matrix (Fin N) (Fin N) A) :
    ∀ {k : ℕ}, (Fin k → Fin N) → (Fin k → Fin N) → A
  | 0, _, _ => 1
  | _ + 1, j, i => u (j 0) (i 0) * magicWord u (Fin.tail j) (Fin.tail i)

private theorem magicWord_of_eq_zero {N k : ℕ} {A : Type*} [Semiring A]
    (u : Matrix (Fin N) (Fin N) A) (hk : k = 0) (j i : Fin k → Fin N) :
    magicWord u j i = 1 := by
  subst hk
  rfl

@[simp]
private theorem magicWord_succ {N m : ℕ} {A : Type*} [Semiring A] (u : Matrix (Fin N) (Fin N) A)
    (j i : Fin (m + 1) → Fin N) :
    magicWord u j i = u (j 0) (i 0) * magicWord u (Fin.tail j) (Fin.tail i) := by
  rfl

private theorem magicWord_eq_list_prod {N : ℕ} {A : Type*} [Semiring A]
    (u : Matrix (Fin N) (Fin N) A) :
    ∀ {k : ℕ} (j i : Fin k → Fin N),
      magicWord u j i = (List.ofFn fun r : Fin k ↦ u (j r) (i r)).prod
  | 0, j, i => by
    rw [magicWord_of_eq_zero u rfl j i, List.ofFn_zero, List.prod_nil]
  | m + 1, j, i => by
    rw [magicWord_succ, List.ofFn_succ, List.prod_cons, magicWord_eq_list_prod]
    rfl

private theorem magicWord_snoc {N : ℕ} {A : Type*} [Semiring A] (u : Matrix (Fin N) (Fin N) A) :
    ∀ {k : ℕ} (j i : Fin k → Fin N) (a b : Fin N),
      magicWord u (Fin.snoc j a) (Fin.snoc i b) = magicWord u j i * u a b
  | 0, j, i, a, b => by
    rw [magicWord_succ, magicWord_of_eq_zero u rfl, magicWord_of_eq_zero u rfl, mul_one, one_mul]
    have h0 : 0 = Fin.last 0 := rfl
    rw [h0, Fin.snoc_last, Fin.snoc_last]
  | m + 1, j, i, a, b => by
    have htail : ∀ (w : Fin (m + 1) → Fin N) (c : Fin N),
        Fin.tail (Fin.snoc (α := fun _ ↦ Fin N) w c) =
          Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail w) c := by
      intro w c
      funext r
      have hr_lt := r.2
      change Fin.snoc (α := fun _ ↦ Fin N) w c r.succ =
        Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail w) c r
      by_cases hr : r.1 < m
      · have e1 : r.succ = (⟨r.1 + 1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        have e2 : r = (⟨r.1, hr⟩ : Fin m).castSucc := Fin.ext rfl
        have s1 := Fin.snoc_castSucc (α := fun _ ↦ Fin N) c w ⟨r.1 + 1, by omega⟩
        have s2 := Fin.snoc_castSucc (α := fun _ ↦ Fin N) c (Fin.tail w) ⟨r.1, hr⟩
        exact (congrArg (Fin.snoc (α := fun _ ↦ Fin N) w c) e1).trans
          (s1.trans (s2.symm.trans
            (congrArg (Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail w) c) e2.symm)))
      · have hr_eq : r = Fin.last m := by
          apply Fin.ext
          dsimp only [Fin.last]
          omega
        subst hr_eq
        change Fin.snoc (α := fun _ ↦ Fin N) w c (Fin.last (m + 1)) =
          Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail w) c (Fin.last m)
        rw [Fin.snoc_last (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]
    have h0 : ∀ (w : Fin (m + 1) → Fin N) (c : Fin N),
        Fin.snoc (α := fun _ ↦ Fin N) w c 0 = w 0 :=
      fun w c ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin N) c w 0
    rw [magicWord_succ, h0, h0, htail, htail, magicWord_snoc, ← mul_assoc]
    rfl

private theorem magicWord_append {N : ℕ} {A : Type*} [Semiring A] (u : Matrix (Fin N) (Fin N) A)
    {k₁ : ℕ} :
    ∀ {k₂ : ℕ} (j i : Fin (k₁ + k₂) → Fin N),
      magicWord u j i =
        magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) (fun r ↦ i (Fin.castAdd k₂ r)) *
          magicWord u (fun s ↦ j (Fin.natAdd k₁ s)) (fun s ↦ i (Fin.natAdd k₁ s))
  | 0, j, i => by
    rw [magicWord_of_eq_zero u rfl, mul_one]
    have hj : (fun r : Fin k₁ ↦ j (Fin.castAdd 0 r)) = j := funext fun r ↦ by
      congr 1
    have hi : (fun r : Fin k₁ ↦ i (Fin.castAdd 0 r)) = i := funext fun r ↦ by
      congr 1
    rw [hj, hi]
  | m + 1, j, i => by
    have hinit_cast : ∀ w : Fin (k₁ + m + 1) → Fin N,
        (fun r : Fin k₁ ↦ (Fin.init w) (Fin.castAdd m r)) =
          fun r : Fin k₁ ↦ w (Fin.castAdd (m + 1) r) := fun w ↦ funext fun r ↦ by
      change w (Fin.castSucc (Fin.castAdd m r)) = w (Fin.castAdd (m + 1) r)
      congr 1
    have hsnoc_nat : ∀ w : Fin (k₁ + m + 1) → Fin N,
        (fun s : Fin (m + 1) ↦ w (Fin.natAdd k₁ s)) =
          Fin.snoc (α := fun _ ↦ Fin N) (fun s : Fin m ↦ (Fin.init w) (Fin.natAdd k₁ s))
            (w (Fin.last (k₁ + m))) := fun w ↦ funext fun s ↦ by
      have hs_lt := s.2
      by_cases hs : s.1 < m
      · have hs' : s = (⟨s.1, hs⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hs', Fin.snoc_castSucc (α := fun _ ↦ Fin N)]
        change w (Fin.natAdd k₁ (⟨s.1, hs⟩ : Fin m).castSucc) =
          w (Fin.castSucc (Fin.natAdd k₁ ⟨s.1, hs⟩))
        congr 1
      · have hs' : s = Fin.last m := by
          apply Fin.ext
          dsimp only [Fin.last]
          omega
        rw [hs', Fin.snoc_last (α := fun _ ↦ Fin N)]
        congr 1
    have hj_snoc : j = Fin.snoc (Fin.init j) (j (Fin.last (k₁ + m))) :=
      (Fin.snoc_init_self j).symm
    have hi_snoc : i = Fin.snoc (Fin.init i) (i (Fin.last (k₁ + m))) :=
      (Fin.snoc_init_self i).symm
    conv_lhs => rw [hj_snoc, hi_snoc]
    rw [magicWord_snoc, magicWord_append u (Fin.init j) (Fin.init i),
      hinit_cast j, hinit_cast i, hsnoc_nat j, hsnoc_nat i, magicWord_snoc, mul_assoc]

private theorem star_magicWord_of_isMagicUnitary {N : ℕ} {A : Type*} [Semiring A] [StarRing A]
    {u : Matrix (Fin N) (Fin N) A} (hu : u.IsMagicUnitary) :
    ∀ {k : ℕ} (j i : Fin k → Fin N),
      star (magicWord u j i) = magicWord u (j ∘ Fin.rev) (i ∘ Fin.rev)
  | 0, j, i => by
    rw [magicWord_of_eq_zero u rfl j i, magicWord_of_eq_zero u rfl, star_one]
  | m + 1, j, i => by
    rw [magicWord_succ, star_mul, star_magicWord_of_isMagicUnitary hu,
      (hu.isStarProjection_entry (j 0) (i 0)).isSelfAdjoint.star_eq]
    have hrev : ∀ w : Fin (m + 1) → Fin N,
        w ∘ Fin.rev = Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail w ∘ Fin.rev) (w 0) := by
      intro w
      funext r
      have hr_lt := r.2
      by_cases hr : r.1 < m
      · have hr' : r = (⟨r.1, hr⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hr', Fin.snoc_castSucc]
        dsimp only [Function.comp_apply, Fin.tail]
        congr 1
        apply Fin.ext
        simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]
        omega
      · have hr' : r = Fin.last m := by
          apply Fin.ext
          dsimp only [Fin.last]
          omega
        rw [hr', Fin.snoc_last]
        dsimp only [Function.comp_apply]
        congr 1
        apply Fin.ext
        simp [Fin.rev, Fin.last]
    rw [hrev j, hrev i, magicWord_snoc]

/-- Tensor-power coaction $\Phi_u^k : \mathcal{S}_N(k) \to (\mathrm{Fin}\,k \to \mathrm{Fin}\,N)
\to A$ sending $x \mapsto (j \mapsto \sum_i x(i) \cdot u_{j_0 i_0} \cdots u_{j_{k-1} i_{k-1}})$. -/
noncomputable def spinCoaction {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (u : Matrix (Fin N) (Fin N) A) (k : ℕ) (x : SpinBox N k) (j : Fin k → Fin N) : A :=
  ∑ i : Fin k → Fin N, algebraMap ℂ A (x i) * magicWord u j i

/-- Definitional formula for `PlanarAlgebra.spinCoaction`. -/
theorem spinCoaction_apply {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (u : Matrix (Fin N) (Fin N) A) (k : ℕ) (x : SpinBox N k) (j : Fin k → Fin N) :
    spinCoaction u k x j = ∑ i : Fin k → Fin N, algebraMap ℂ A (x i) * magicWord u j i := by
  rfl

/-- Fixed-point $\mathbb{C}$-subspace $\mathrm{Fix}(u^{\otimes k}) \subseteq \mathcal{S}_N(k)$ of
the tensor-power coaction `spinCoaction u k`. -/
noncomputable def spinCoactionFixedSubmodule {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (u : Matrix (Fin N) (Fin N) A) (k : ℕ) : Submodule ℂ (SpinBox N k) where
  carrier := {x | ∀ j : Fin k → Fin N, spinCoaction u k x j = algebraMap ℂ A (x j)}
  zero_mem' j := by simp [spinCoaction_apply]
  add_mem' {x y} hx hy j := by
    simp only [spinCoaction_apply, Pi.add_apply, map_add, add_mul, sum_add_distrib]
    rw [← spinCoaction_apply, ← spinCoaction_apply, hx j, hy j]
  smul_mem' c {x} hx j := by
    simp only [spinCoaction_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum]
    rw [← spinCoaction_apply, hx j]

/-- Membership characterization for `PlanarAlgebra.spinCoactionFixedSubmodule`. -/
@[simp, grind =]
theorem mem_spinCoactionFixedSubmodule_iff {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (u : Matrix (Fin N) (Fin N) A) (k : ℕ) (x : SpinBox N k) :
    x ∈ spinCoactionFixedSubmodule u k ↔
      ∀ j : Fin k → Fin N, spinCoaction u k x j = algebraMap ℂ A (x j) := by
  rfl

private theorem sum_fin_cons {N m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (m + 1) → Fin N) → M) :
    (∑ i : Fin (m + 1) → Fin N, f i) =
      ∑ a : Fin N, ∑ i' : Fin m → Fin N, f (Fin.cons a i') := by
  let e : (Fin N × (Fin m → Fin N)) ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun i ↦ (i 0, Fin.tail i)
      left_inv := fun ⟨a, i'⟩ ↦ by
        apply Prod.ext
        · exact Fin.cons_zero (α := fun _ ↦ Fin N) a i'
        · exact Fin.tail_cons (α := fun _ ↦ Fin N) a i'
      right_inv := fun i ↦ Fin.cons_self_tail i }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ f fun _ ↦ rfl).symm

private theorem sum_fin_snoc {N m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (m + 1) → Fin N) → M) :
    (∑ i : Fin (m + 1) → Fin N, f i) =
      ∑ i' : Fin m → Fin N, ∑ a : Fin N, f (Fin.snoc i' a) := by
  let e : ((Fin m → Fin N) × Fin N) ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun i ↦ (Fin.init i, i (Fin.last m))
      left_inv := fun ⟨i', a⟩ ↦ by
        apply Prod.ext
        · exact Fin.init_snoc (α := fun _ ↦ Fin N) a i'
        · exact Fin.snoc_last (α := fun _ ↦ Fin N) a i'
      right_inv := fun i ↦ Fin.snoc_init_self i }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ f fun _ ↦ rfl).symm

private theorem sum_fin_two {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Fin N) → M) :
    (∑ i : Fin 2 → Fin N, f i) = ∑ a : Fin N, ∑ b : Fin N, f ![a, b] := by
  let e : (Fin N × Fin N) ≃ (Fin 2 → Fin N) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by
        funext r
        rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
        · rfl
        · rfl }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ f fun _ ↦ rfl).symm

private theorem magicWord_two {N : ℕ} {A : Type*} [Semiring A]
    (u : Matrix (Fin N) (Fin N) A) (j : Fin 2 → Fin N) (a b : Fin N) :
    magicWord u j ![a, b] = u (j 0) a * u (j 1) b := by
  rw [magicWord_succ, magicWord_succ, magicWord_of_eq_zero u rfl, mul_one]
  rfl

private theorem spinUnit_two_eq {N : ℕ} (j : Fin 2 → Fin N) :
    spinUnit N 2 j = if j 0 = j 1 then 1 else 0 := by
  have hiff : (∀ c : Fin 2, spinPortMatrix j 0 c = spinPortMatrix j 1 c) ↔ j 0 = j 1 := by
    rw [Fin.forall_fin_two]
    simp only [spinPortMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
  rw [spinUnit_apply]
  by_cases h : j 0 = j 1
  · rw [ite_true_of (hiff.mpr h), ite_true_of h]
  · rw [ite_false_of (mt hiff.mp h), ite_false_of h]

private theorem sum_fin_append {N k₁ k₂ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (k₁ + k₂) → Fin N) → M) :
    (∑ i : Fin (k₁ + k₂) → Fin N, f i) =
      ∑ i₁ : Fin k₁ → Fin N, ∑ i₂ : Fin k₂ → Fin N, f (Fin.append i₁ i₂) := by
  let e : ((Fin k₁ → Fin N) × (Fin k₂ → Fin N)) ≃ (Fin (k₁ + k₂) → Fin N) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun i ↦ (fun r ↦ i (Fin.castAdd k₂ r), fun s ↦ i (Fin.natAdd k₁ s))
      left_inv := fun ⟨i₁, i₂⟩ ↦ by
        dsimp only
        exact Prod.ext (funext fun r ↦ Fin.append_left i₁ i₂ r)
          (funext fun s ↦ Fin.append_right i₁ i₂ s)
      right_inv := fun i ↦ by
        dsimp only
        funext t
        have ht_lt := t.2
        by_cases ht : t.1 < k₁
        · have ht' : t = Fin.castAdd k₂ ⟨t.1, ht⟩ := Fin.ext rfl
          rw [ht', Fin.append_left]
        · have ht' : t = Fin.natAdd k₁ ⟨t.1 - k₁, by omega⟩ := by
            apply Fin.ext
            simp only [Fin.val_natAdd]
            omega
          rw [ht', Fin.append_right] }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ f fun _ ↦ rfl).symm

/-- For any magic unitary `u : Matrix (Fin N) (Fin N) A`, the fixed-point spaces
`spinCoactionFixedSubmodule u k` form a planar $*$-subalgebra of $\mathcal{S}_N$! -/
noncomputable def spinCoactionPlanarSubalgebra {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {u : Matrix (Fin N) (Fin N) A} (hu : u.IsMagicUnitary) :
    SpinPlanarSubalgebra N where
  space := spinCoactionFixedSubmodule u
  unit0_mem := by
    rw [mem_spinCoactionFixedSubmodule_iff]
    intro j
    rw [spinCoaction_apply, Fintype.sum_eq_single j]
    · rw [magicWord_of_eq_zero u rfl, mul_one]
    · intro i hi
      exact False.elim (hi (Subsingleton.elim i j))
  unit2_mem := by
    rw [mem_spinCoactionFixedSubmodule_iff]
    intro j
    rw [spinCoaction_apply, sum_fin_two]
    have hstep0 :
        (∑ a : Fin N, ∑ b : Fin N,
          algebraMap ℂ A (spinUnit N 2 ![a, b]) * magicWord u j ![a, b]) =
        ∑ a : Fin N, ∑ b : Fin N,
          algebraMap ℂ A (if a = b then (1 : ℂ) else 0) * (u (j 0) a * u (j 1) b) := by
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      rw [spinUnit_two_eq, magicWord_two]
      rfl
    rw [hstep0]
    have hinner : ∀ a : Fin N,
        (∑ b : Fin N, algebraMap ℂ A (if a = b then (1 : ℂ) else 0) * (u (j 0) a * u (j 1) b)) =
          u (j 0) a * u (j 1) a := by
      intro a
      rw [Fintype.sum_eq_single a]
      · simp
      · intro b hb
        simp [hb.symm]
    simp_rw [hinner]
    rw [spinUnit_two_eq j]
    by_cases h01 : j 0 = j 1
    · rw [h01, ite_true_of rfl, map_one]
      have hcongr : (∑ a : Fin N, u (j 1) a * u (j 1) a) = ∑ a : Fin N, u (j 1) a :=
        sum_congr rfl fun a _ ↦ (hu.isStarProjection_entry (j 1) a).isIdempotentElem.eq
      rw [hcongr]
      exact hu.row_sum (j 1)
    · rw [ite_false_of h01, map_zero]
      exact sum_eq_zero fun a _ ↦ hu.col_ortho (j 0) (j 1) a h01
  boxProduct_mem := by
    intro k₁ k₂ x y hx hy
    rw [mem_spinCoactionFixedSubmodule_iff] at hx hy ⊢
    intro j
    rw [spinCoaction_apply, sum_fin_append]
    have hterm : ∀ (i₁ : Fin k₁ → Fin N) (i₂ : Fin k₂ → Fin N),
        algebraMap ℂ A (spinBoxProduct N k₁ k₂ x y (Fin.append i₁ i₂)) *
          magicWord u j (Fin.append i₁ i₂) =
        (algebraMap ℂ A (x i₁) * magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) i₁) *
          (algebraMap ℂ A (y i₂) * magicWord u (fun s ↦ j (Fin.natAdd k₁ s)) i₂) := by
      intro i₁ i₂
      rw [magicWord_append, spinBoxProduct_apply]
      have hL : (fun r ↦ Fin.append i₁ i₂ (Fin.castAdd k₂ r)) = i₁ :=
        funext fun r ↦ Fin.append_left i₁ i₂ r
      have hR : (fun s ↦ Fin.append i₁ i₂ (Fin.natAdd k₁ s)) = i₂ :=
        funext fun s ↦ Fin.append_right i₁ i₂ s
      rw [hL, hR, map_mul]
      have hcomm : Commute (algebraMap ℂ A (y i₂))
          (magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) i₁) :=
        Algebra.commutes (y i₂) _
      calc (algebraMap ℂ A (x i₁) * algebraMap ℂ A (y i₂)) *
            (magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) i₁ *
              magicWord u (fun s ↦ j (Fin.natAdd k₁ s)) i₂)
        = algebraMap ℂ A (x i₁) * (algebraMap ℂ A (y i₂) *
            magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) i₁) *
            magicWord u (fun s ↦ j (Fin.natAdd k₁ s)) i₂ := by simp [mul_assoc]
      _ = algebraMap ℂ A (x i₁) * (magicWord u (fun r ↦ j (Fin.castAdd k₂ r)) i₁ *
            algebraMap ℂ A (y i₂)) *
            magicWord u (fun s ↦ j (Fin.natAdd k₁ s)) i₂ := by rw [hcomm.eq]
      _ = _ := by simp [mul_assoc]
    simp_rw [hterm, ← mul_sum, ← sum_mul]
    rw [← spinCoaction_apply, ← spinCoaction_apply, hx _, hy _, ← map_mul, ← spinBoxProduct_apply]
  star_mem := by
    intro k x hx
    rw [mem_spinCoactionFixedSubmodule_iff] at hx ⊢
    intro j
    have hxj := congrArg star (hx (j ∘ Fin.rev))
    have hmap_star : ∀ z : ℂ, star (algebraMap ℂ A z) = algebraMap ℂ A (star z) := by
      intro z
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    rw [spinCoaction_apply, star_sum] at hxj
    have hterm : ∀ i : Fin k → Fin N,
        star (algebraMap ℂ A (x i) * magicWord u (j ∘ Fin.rev) i) =
          algebraMap ℂ A (star (x i)) * magicWord u j (i ∘ Fin.rev) := by
      intro i
      rw [star_mul, star_magicWord_of_isMagicUnitary hu, hmap_star]
      have hrev2 : (j ∘ Fin.rev) ∘ Fin.rev = j := by
        funext r
        simp
      rw [hrev2]
      exact (Algebra.commutes (star (x i)) _).symm
    simp_rw [hterm] at hxj
    rw [hmap_star] at hxj
    let revEquiv : (Fin k → Fin N) ≃ (Fin k → Fin N) :=
      { toFun := fun i ↦ i ∘ Fin.rev
        invFun := fun i ↦ i ∘ Fin.rev
        left_inv := fun i ↦ by
          funext r
          simp
        right_inv := fun i ↦ by
          funext r
          simp }
    rw [spinCoaction_apply, spinStar_apply]
    have hsum_eq :
        (∑ i' : Fin k → Fin N, algebraMap ℂ A (spinStar N k x i') * magicWord u j i') =
          ∑ i : Fin k → Fin N, algebraMap ℂ A (star (x i)) * magicWord u j (i ∘ Fin.rev) := by
      symm
      refine Fintype.sum_equiv revEquiv
        (fun i ↦ algebraMap ℂ A (star (x i)) * magicWord u j (i ∘ Fin.rev))
        (fun i' ↦ algebraMap ℂ A (spinStar N k x i') * magicWord u j i') fun i ↦ ?_
      have hrev_apply : revEquiv i = i ∘ Fin.rev := rfl
      rw [hrev_apply, spinStar_apply]
      have hi : (i ∘ Fin.rev) ∘ Fin.rev = i := by
        funext r
        simp
      rw [hi]
    rw [hsum_eq]
    exact hxj
  tangle_mem := by
    intro k₁ k₂ T
    induction T with
    | id _ =>
      intro _ hx
      rw [ElemSpinTangle.eval_id]
      exact hx
    | comp T₂ T₁ ih₂ ih₁ =>
      intro _ hx
      rw [ElemSpinTangle.eval_comp, LinearMap.comp_apply]
      exact ih₂ (ih₁ hx)
    | rotate k =>
      intro x hx
      rw [ElemSpinTangle.eval_rotate]
      rcases k with _ | m
      · rw [spinRotate_zero]
        exact hx
      · rw [mem_spinCoactionFixedSubmodule_iff] at hx ⊢
        intro j
        -- Frobenius shift identity: left-multiply `hx (Fin.cons j₀ (Fin.init j))` by `u j₀ s`
        -- and sum over `j₀ : Fin N`.
        let j' : Fin m → Fin N := Fin.init j
        let r_last : Fin N := j (Fin.last m)
        have hfrob : ∀ s : Fin N,
            (∑ i' : Fin m → Fin N, algebraMap ℂ A (x (Fin.cons s i')) * magicWord u j' i') =
              ∑ j₀ : Fin N, algebraMap ℂ A (x (Fin.cons j₀ j')) * u j₀ s := by
          intro s
          have hstep : ∀ j₀ : Fin N,
              u j₀ s * spinCoaction u (m + 1) x (Fin.cons j₀ j') =
                u j₀ s * algebraMap ℂ A (x (Fin.cons j₀ j')) := by
            intro j₀
            rw [hx (Fin.cons j₀ j')]
          have hsum_j0 := sum_congr rfl fun j₀ (_ : j₀ ∈ univ) ↦ hstep j₀
          have hLHS : (∑ j₀ : Fin N, u j₀ s * spinCoaction u (m + 1) x (Fin.cons j₀ j')) =
              ∑ i' : Fin m → Fin N, algebraMap ℂ A (x (Fin.cons s i')) * magicWord u j' i' := by
            simp_rw [spinCoaction_apply, sum_fin_cons, mul_sum]
            rw [sum_comm]
            have hcollapse_a : ∀ a : Fin N,
                (∑ j₀ : Fin N, ∑ i' : Fin m → Fin N,
                  u j₀ s * (algebraMap ℂ A (x (Fin.cons a i')) *
                    magicWord u (Fin.cons j₀ j') (Fin.cons a i'))) =
                if s = a then
                  ∑ i' : Fin m → Fin N, algebraMap ℂ A (x (Fin.cons a i')) * magicWord u j' i'
                else 0 := by
              intro a
              rw [sum_comm]
              by_cases hsa : s = a
              · subst hsa
                rw [ite_true_of rfl]
                refine sum_congr rfl fun i' _ ↦ ?_
                have hterm_j0 : ∀ j₀ : Fin N,
                    u j₀ s * (algebraMap ℂ A (x (Fin.cons s i')) *
                      magicWord u (Fin.cons j₀ j') (Fin.cons s i')) =
                    algebraMap ℂ A (x (Fin.cons s i')) *
                      (u j₀ s * magicWord u j' i') := by
                  intro j₀
                  rw [magicWord_succ, Fin.cons_zero, Fin.cons_zero,
                    Fin.tail_cons (α := fun _ ↦ Fin N), Fin.tail_cons (α := fun _ ↦ Fin N),
                    ← mul_assoc, ← Algebra.commutes (x (Fin.cons s i')) (u j₀ s),
                    mul_assoc, ← mul_assoc (u j₀ s) (u j₀ s),
                    (hu.isStarProjection_entry j₀ s).isIdempotentElem.eq]
                simp_rw [hterm_j0, ← mul_sum, ← sum_mul, hu.col_sum s, one_mul]
              · rw [ite_false_of hsa]
                refine sum_eq_zero fun i' _ ↦ sum_eq_zero fun j₀ _ ↦ ?_
                rw [magicWord_succ, Fin.cons_zero, Fin.cons_zero,
                  Fin.tail_cons (α := fun _ ↦ Fin N), Fin.tail_cons (α := fun _ ↦ Fin N),
                  ← mul_assoc, ← Algebra.commutes (x (Fin.cons a i')) (u j₀ s),
                  mul_assoc, ← mul_assoc (u j₀ s) (u j₀ a),
                  hu.row_ortho j₀ s a hsa, zero_mul, mul_zero]
            simp_rw [hcollapse_a]
            rw [Fintype.sum_eq_single s]
            · simp
            · intro a ha
              simp [ha.symm]
          rw [← hLHS, hsum_j0]
          refine sum_congr rfl fun j₀ _ ↦ (Algebra.commutes _ _).symm
        -- Right-multiply `hfrob s` by `u r_last s` and sum over `s : Fin N`.
        have hj_snoc : j = Fin.snoc j' r_last := (Fin.snoc_init_self j).symm
        rw [spinCoaction_apply, sum_fin_snoc]
        have hrot_snoc : ∀ (i' : Fin m → Fin N) (s : Fin N),
            spinRotate N (m + 1) x (Fin.snoc i' s) = x (Fin.cons s i') := by
          intro i' s
          rw [spinRotate_succ_apply, Fin.snoc_last (α := fun _ ↦ Fin N),
            Fin.init_snoc (α := fun _ ↦ Fin N)]
        have hstep_rot :
            (∑ i' : Fin m → Fin N, ∑ s : Fin N,
              algebraMap ℂ A (spinRotate N (m + 1) x (Fin.snoc i' s)) *
                magicWord u j (Fin.snoc i' s)) =
            ∑ s : Fin N,
              (∑ i' : Fin m → Fin N, algebraMap ℂ A (x (Fin.cons s i')) * magicWord u j' i') *
                u r_last s := by
          rw [sum_comm]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun i' _ ↦ ?_
          have hmw_j : magicWord u j (Fin.snoc i' s) = magicWord u j' i' * u r_last s := by
            conv_lhs => rw [hj_snoc]
            exact magicWord_snoc u j' i' r_last s
          rw [hrot_snoc i' s, hmw_j, ← mul_assoc]
        rw [hstep_rot]
        have hLHS2 : (∑ s : Fin N,
            (∑ i' : Fin m → Fin N, algebraMap ℂ A (x (Fin.cons s i')) * magicWord u j' i') *
              u r_last s) =
            ∑ s : Fin N, (∑ j₀ : Fin N, algebraMap ℂ A (x (Fin.cons j₀ j')) * u j₀ s) *
              u r_last s :=
          sum_congr rfl fun s _ ↦ by rw [hfrob s]
        rw [hLHS2]
        have hswap_sum :
            (∑ s : Fin N, (∑ j₀ : Fin N, algebraMap ℂ A (x (Fin.cons j₀ j')) * u j₀ s) *
              u r_last s) =
            ∑ j₀ : Fin N, algebraMap ℂ A (x (Fin.cons j₀ j')) *
              ∑ s : Fin N, u j₀ s * u r_last s := by
          calc _ = ∑ s : Fin N, ∑ j₀ : Fin N,
                algebraMap ℂ A (x (Fin.cons j₀ j')) * (u j₀ s * u r_last s) :=
              sum_congr rfl fun s _ ↦ by
                rw [sum_mul]
                exact sum_congr rfl fun j₀ _ ↦ mul_assoc _ _ _
            _ = ∑ j₀ : Fin N, ∑ s : Fin N,
                algebraMap ℂ A (x (Fin.cons j₀ j')) * (u j₀ s * u r_last s) := sum_comm
            _ = _ := sum_congr rfl fun j₀ _ ↦ (mul_sum _ _ _).symm
        rw [hswap_sum]
        rw [Fintype.sum_eq_single r_last]
        · have hidem : (∑ s : Fin N, u r_last s * u r_last s) = 1 := by
            have hcongr : (∑ s : Fin N, u r_last s * u r_last s) = ∑ s : Fin N, u r_last s :=
              sum_congr rfl fun s _ ↦ (hu.isStarProjection_entry r_last s).isIdempotentElem.eq
            rw [hcongr]
            exact hu.row_sum r_last
          rw [hidem, mul_one, spinRotate_succ_apply]
        · intro j₀ hj₀
          have hortho : (∑ s : Fin N, u j₀ s * u r_last s) = 0 :=
            sum_eq_zero fun s _ ↦ hu.col_ortho j₀ r_last s hj₀
          rw [hortho, mul_zero]
    | sumExtend k =>
      intro x hx
      rw [ElemSpinTangle.eval_sumExtend]
      rw [mem_spinCoactionFixedSubmodule_iff] at hx ⊢
      intro j
      rw [spinCoaction_apply, sum_fin_snoc]
      have hj_snoc : j = Fin.snoc (Fin.init j) (j (Fin.last k)) := (Fin.snoc_init_self j).symm
      conv_lhs =>
        enter [2, i', 2, l]
        rw [hj_snoc, magicWord_snoc, spinSumExtend_apply, Fin.init_snoc, ← mul_assoc]
      simp_rw [← mul_sum, hu.row_sum (j (Fin.last k)), mul_one]
      rw [← spinCoaction_apply, hx (Fin.init j), spinSumExtend_apply]
    | dupExtend m =>
      intro x hx
      rw [ElemSpinTangle.eval_dupExtend]
      rw [mem_spinCoactionFixedSubmodule_iff] at hx ⊢
      intro j
      rw [spinCoaction_apply, sum_fin_snoc]
      have hj_snoc : j = Fin.snoc (Fin.init j) (j (Fin.last (m + 1))) :=
        (Fin.snoc_init_self j).symm
      have hinner : ∀ i' : Fin (m + 1) → Fin N,
          (∑ a : Fin N, algebraMap ℂ A (spinDupExtend N m x (Fin.snoc i' a)) *
            magicWord u j (Fin.snoc i' a)) =
          algebraMap ℂ A (x i') * magicWord u (Fin.init j) i' *
            u (j (Fin.last (m + 1))) (i' (Fin.last m)) := by
        intro i'
        rw [Fintype.sum_eq_single (i' (Fin.last m))]
        · have hmw_j : magicWord u j (Fin.snoc i' (i' (Fin.last m))) =
              magicWord u (Fin.init j) i' * u (j (Fin.last (m + 1))) (i' (Fin.last m)) := by
            conv_lhs => rw [hj_snoc]
            exact magicWord_snoc u (Fin.init j) i' (j (Fin.last (m + 1))) (i' (Fin.last m))
          rw [hmw_j, spinDupExtend_apply]
          have heq : (Fin.snoc (α := fun _ ↦ Fin N) i' (i' (Fin.last m)))
              (Fin.castSucc (Fin.last m)) =
              (Fin.snoc (α := fun _ ↦ Fin N) i' (i' (Fin.last m))) (Fin.last (m + 1)) := by
            rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]
          rw [ite_true_of heq, Fin.init_snoc (α := fun _ ↦ Fin N), ← mul_assoc]
        · intro a ha
          rw [spinDupExtend_apply]
          have hne : (Fin.snoc (α := fun _ ↦ Fin N) i' a) (Fin.castSucc (Fin.last m)) ≠
              (Fin.snoc (α := fun _ ↦ Fin N) i' a) (Fin.last (m + 1)) := by
            rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]
            exact ha.symm
          rw [ite_false_of hne, map_zero, zero_mul]
      simp_rw [hinner]
      -- Expand `i'` one more step via `sum_fin_snoc` to pair `u (j_m) b * u (j_{m+1}) b`.
      rw [sum_fin_snoc]
      let j₀ : Fin m → Fin N := Fin.init (Fin.init j)
      let c₁ : Fin N := (Fin.init j) (Fin.last m)
      let c₂ : Fin N := j (Fin.last (m + 1))
      have hinit_snoc : Fin.init j = Fin.snoc j₀ c₁ := (Fin.snoc_init_self (Fin.init j)).symm
      have hc₁ : c₁ = j (Fin.castSucc (Fin.last m)) := rfl
      have hprod : ∀ (i₀ : Fin m → Fin N) (b : Fin N),
          algebraMap ℂ A (x (Fin.snoc i₀ b)) *
            magicWord u (Fin.init j) (Fin.snoc i₀ b) *
              u c₂ ((Fin.snoc (α := fun _ ↦ Fin N) i₀ b) (Fin.last m)) =
          if c₁ = c₂ then
            algebraMap ℂ A (x (Fin.snoc i₀ b)) * magicWord u (Fin.init j) (Fin.snoc i₀ b)
          else 0 := by
        intro i₀ b
        have hmw_init : magicWord u (Fin.init j) (Fin.snoc i₀ b) =
            magicWord u j₀ i₀ * u c₁ b := by
          conv_lhs => rw [hinit_snoc]
          exact magicWord_snoc u j₀ i₀ c₁ b
        rw [Fin.snoc_last (α := fun _ ↦ Fin N), hmw_init, mul_assoc, mul_assoc]
        by_cases hc : c₁ = c₂
        · rw [ite_true_of hc, hc, (hu.isStarProjection_entry c₂ b).isIdempotentElem.eq,
            ← hc, ← mul_assoc]
        · rw [ite_false_of hc, hu.col_ortho c₁ c₂ b hc, mul_zero, mul_zero]
      rw [sum_congr rfl fun i₀ _ ↦ sum_congr rfl fun b _ ↦ hprod i₀ b]
      by_cases hc : c₁ = c₂
      · have hsum_true :
            (∑ i₀ : Fin m → Fin N, ∑ b : Fin N,
              if c₁ = c₂ then
                algebraMap ℂ A (x (Fin.snoc i₀ b)) * magicWord u (Fin.init j) (Fin.snoc i₀ b)
              else 0) =
            ∑ i₀ : Fin m → Fin N, ∑ b : Fin N,
              algebraMap ℂ A (x (Fin.snoc i₀ b)) * magicWord u (Fin.init j) (Fin.snoc i₀ b) :=
          sum_congr rfl fun i₀ _ ↦ sum_congr rfl fun b _ ↦ ite_true_of hc _ _
        rw [hsum_true,
          ← sum_fin_snoc (fun i' ↦ algebraMap ℂ A (x i') * magicWord u (Fin.init j) i'),
          ← spinCoaction_apply, hx (Fin.init j), spinDupExtend_apply, ite_true_of (hc₁ ▸ hc)]
      · have hsum_false :
            (∑ i₀ : Fin m → Fin N, ∑ b : Fin N,
              if c₁ = c₂ then
                algebraMap ℂ A (x (Fin.snoc i₀ b)) * magicWord u (Fin.init j) (Fin.snoc i₀ b)
              else 0) = 0 :=
          sum_eq_zero fun i₀ _ ↦ sum_eq_zero fun b _ ↦ ite_false_of hc _ _
        rw [hsum_false, spinDupExtend_apply, ite_false_of (hc₁ ▸ hc), map_zero]
    | sumContract k =>
      intro y hy
      rw [ElemSpinTangle.eval_sumContract]
      rw [mem_spinCoactionFixedSubmodule_iff] at hy ⊢
      intro j
      have hstep : ∀ s : Fin N,
          spinCoaction u (k + 1) y (Fin.snoc j s) = algebraMap ℂ A (y (Fin.snoc j s)) :=
        fun s ↦ hy (Fin.snoc j s)
      have hsum_s := sum_congr rfl fun s (_ : s ∈ univ) ↦ hstep s
      have hLHS : (∑ s : Fin N, spinCoaction u (k + 1) y (Fin.snoc j s)) =
          spinCoaction u k (spinSumContract N k y) j := by
        simp_rw [spinCoaction_apply, sum_fin_snoc]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
        simp_rw [magicWord_snoc, ← mul_assoc, ← mul_sum, hu.col_sum _, mul_one]
        rw [spinSumContract_apply, map_sum, sum_mul]
      rw [← hLHS, hsum_s, spinSumContract_apply, map_sum]
    | diagContract m =>
      intro y hy
      rw [ElemSpinTangle.eval_diagContract]
      rw [mem_spinCoactionFixedSubmodule_iff] at hy ⊢
      intro j
      have hdiag := hy (Fin.snoc j (j (Fin.last m)))
      rw [spinCoaction_apply, sum_fin_snoc] at hdiag
      have hinner : ∀ i : Fin (m + 1) → Fin N,
          (∑ b : Fin N, algebraMap ℂ A (y (Fin.snoc i b)) *
            magicWord u (Fin.snoc j (j (Fin.last m))) (Fin.snoc i b)) =
          algebraMap ℂ A (y (Fin.snoc i (i (Fin.last m)))) * magicWord u j i := by
        intro i
        have hmw : magicWord u j i =
            magicWord u (Fin.init j) (Fin.init i) * u (j (Fin.last m)) (i (Fin.last m)) := by
          conv_lhs => rw [(Fin.snoc_init_self j).symm, (Fin.snoc_init_self i).symm]
          exact magicWord_snoc u (Fin.init j) (Fin.init i) (j (Fin.last m)) (i (Fin.last m))
        rw [Fintype.sum_eq_single (i (Fin.last m))]
        · rw [magicWord_snoc, hmw, mul_assoc (magicWord u (Fin.init j) (Fin.init i)),
            (hu.isStarProjection_entry (j (Fin.last m)) (i (Fin.last m))).isIdempotentElem.eq,
            ← hmw]
        · intro b hb
          rw [magicWord_snoc, hmw, mul_assoc (magicWord u (Fin.init j) (Fin.init i)),
            hu.row_ortho (j (Fin.last m)) (i (Fin.last m)) b hb.symm, mul_zero, mul_zero]
      simp_rw [hinner] at hdiag
      rw [spinCoaction_apply, spinDiagContract_apply]
      simp_rw [spinDiagContract_apply]
      exact hdiag

/-- Degree-`k` box space of `spinCoactionPlanarSubalgebra hu`. -/
@[simp, grind =]
theorem spinCoactionPlanarSubalgebra_space {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {u : Matrix (Fin N) (Fin N) A} (hu : u.IsMagicUnitary) (k : ℕ) :
    (spinCoactionPlanarSubalgebra hu).space k = spinCoactionFixedSubmodule u k := by
  rfl

/-- **Converse magic-unitary criterion via $2$-box unit and $L_{2,1}(E_1)$ intertwining**: for any
unitary matrix `u : Matrix (Fin N) (Fin N) A` (`u * uᴴ = 1` and `uᴴ * u = 1`) over a unital
$C^*$-algebra `A` with compatible $*$-order, `u` is a magic unitary **if and only if**
`spinUnit N 2 ∈ spinCoactionFixedSubmodule u 2` and `spinDiagContract N 0` intertwines
`spinCoaction u 2` with `spinCoaction u 1`
(`∀ a b k, u k a * u k b = if a = b then u k a else 0`). -/
theorem isMagicUnitary_iff_spinUnit_and_diagContract {N : ℕ} {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u : Matrix (Fin N) (Fin N) A}
    (hunit : u * u.conjTranspose = 1 ∧ u.conjTranspose * u = 1) :
    u.IsMagicUnitary ↔
      (spinUnit N 2 ∈ spinCoactionFixedSubmodule u 2 ∧
        ∀ k a b : Fin N, u k a * u k b = if a = b then u k a else 0) := by
  refine ⟨fun hu ↦ ⟨(spinCoactionPlanarSubalgebra hu).unit2_mem, fun k a b ↦ ?_⟩,
    fun ⟨hu2, hdiag⟩ ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab
      rw [ite_true_of rfl]
      exact (hu.isStarProjection_entry k a).isIdempotentElem.eq
    · rw [ite_false_of hab]
      exact hu.row_ortho k a b hab
  · -- Step 1: `spinUnit N 2 ∈ Fix(u^{\otimes 2})` implies `u * u.transpose = 1`.
    have huut : u * u.transpose = 1 := by
      apply Matrix.ext
      intro k l
      have hkl := (mem_spinCoactionFixedSubmodule_iff u 2 (spinUnit N 2)).mp hu2 ![k, l]
      rw [spinCoaction_apply, sum_fin_two] at hkl
      have hstep0 :
          (∑ a : Fin N, ∑ b : Fin N,
            algebraMap ℂ A (spinUnit N 2 ![a, b]) * magicWord u ![k, l] ![a, b]) =
          ∑ a : Fin N, u k a * u l a := by
        calc _ = ∑ a : Fin N, ∑ b : Fin N,
              algebraMap ℂ A (if a = b then (1 : ℂ) else 0) * (u k a * u l b) :=
            sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
              rw [spinUnit_two_eq, magicWord_two]
              rfl
          _ = ∑ a : Fin N, u k a * u l a := sum_congr rfl fun a _ ↦ by
              rw [Fintype.sum_eq_single a]
              · simp
              · intro b hb
                simp [hb.symm]
      rw [hstep0] at hkl
      have hrhs : spinUnit N 2 ![k, l] = if k = l then 1 else 0 := by
        rw [spinUnit_two_eq]
        rfl
      rw [hrhs] at hkl
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      rw [hkl, Matrix.one_apply]
      by_cases h : k = l
      · rw [ite_true_of h, ite_true_of h, map_one]
      · rw [ite_false_of h, ite_false_of h, map_zero]
    -- Step 2: Uniqueness of inverse gives `u.transpose = u.conjTranspose`, hence self-adjointness!
    have htr_eq : u.transpose = u.conjTranspose := by
      calc u.transpose = (u.conjTranspose * u) * u.transpose := by rw [hunit.2, one_mul]
        _ = u.conjTranspose * (u * u.transpose) := by rw [Matrix.mul_assoc]
        _ = u.conjTranspose := by rw [huut, mul_one]
    have hproj : ∀ k a : Fin N, IsStarProjection (u k a) := by
      intro k a
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]
        simpa using hdiag k a a
      · rw [IsSelfAdjoint, ← Matrix.conjTranspose_apply, ← htr_eq, Matrix.transpose_apply]
    have hline : u.IsLineSumOne := by
      rw [Matrix.isLineSumOne_iff]
      refine ⟨fun k ↦ ?_, fun a ↦ ?_⟩
      · have hkk := congrArg (fun M : Matrix (Fin N) (Fin N) A ↦ M k k) huut
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
        simp_rw [(hproj k _).isIdempotentElem.eq] at hkk
        exact hkk
      · have htu : u.transpose * u = 1 := by
          rw [htr_eq]
          exact hunit.2
        have haa := congrArg (fun M : Matrix (Fin N) (Fin N) A ↦ M a a) htu
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at haa
        simp_rw [(hproj _ a).isIdempotentElem.eq] at haa
        exact haa
    exact Matrix.isMagicUnitary_of_isStarProjection_of_isLineSumOne hproj hline

/-- Canonical commutative magic unitary `u_G : Matrix (Fin N) (Fin N) (G → ℂ)` of a finite
permutation subgroup `G ≤ Equiv.Perm (Fin N)`, given by `(u_G i j) σ = δ_{i, σ(j)}`. -/
def classicalPermMagicUnitary {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    Matrix (Fin N) (Fin N) (G → ℂ) :=
  Matrix.of fun i j σ ↦ if i = σ.1 j then 1 else 0

/-- `classicalPermMagicUnitary G` is a magic unitary over `G → ℂ`. -/
theorem isMagicUnitary_classicalPermMagicUnitary {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    (classicalPermMagicUnitary G).IsMagicUnitary where
  isStarProjection_entry i j := by
    refine ⟨?_, ?_⟩
    · ext σ
      by_cases h : i = σ.1 j
      · simp [classicalPermMagicUnitary, h]
      · simp [classicalPermMagicUnitary, h]
    · rw [IsSelfAdjoint]
      ext σ
      by_cases h : i = σ.1 j
      · simp [classicalPermMagicUnitary, h]
      · simp [classicalPermMagicUnitary, h]
  row_sum i := by
    ext σ
    rw [Finset.sum_apply σ univ]
    change (∑ j : Fin N, if i = σ.1 j then (1 : ℂ) else 0) = 1
    rw [Fintype.sum_eq_single (σ.1.symm i)]
    · simp
    · intro j hj
      have hne : i ≠ σ.1 j := fun h ↦
        hj (σ.1.injective (h.symm.trans (Equiv.apply_symm_apply σ.1 i).symm))
      simp [hne]
  col_sum j := by
    ext σ
    rw [Finset.sum_apply σ univ]
    change (∑ i : Fin N, if i = σ.1 j then (1 : ℂ) else 0) = 1
    simp
  row_ortho i j k hjk := by
    ext σ
    change (if i = σ.1 j then (1 : ℂ) else 0) * (if i = σ.1 k then 1 else 0) = 0
    by_cases hij : i = σ.1 j
    · have hik : i ≠ σ.1 k := fun h ↦ hjk (σ.1.injective (hij.symm.trans h))
      rw [ite_true_of hij, ite_false_of hik, mul_zero]
    · rw [ite_false_of hij, zero_mul]
  col_ortho i k j hik := by
    ext σ
    change (if i = σ.1 j then (1 : ℂ) else 0) * (if k = σ.1 j then 1 else 0) = 0
    by_cases hij : i = σ.1 j
    · have hkj : k ≠ σ.1 j := fun h ↦ hik (hij.trans h.symm)
      rw [ite_true_of hij, ite_false_of hkj, mul_zero]
    · rw [ite_false_of hij, zero_mul]

private theorem magicWord_classicalPermMagicUnitary {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    ∀ {k : ℕ} (j i : Fin k → Fin N) (σ : G),
      magicWord (classicalPermMagicUnitary G) j i σ = if j = σ.1 ∘ i then 1 else 0
  | 0, j, i, σ => by
    have heq : j = σ.1 ∘ i := Subsingleton.elim _ _
    rw [magicWord_of_eq_zero _ rfl, Pi.one_apply, ite_true_of heq]
  | m + 1, j, i, σ => by
    rw [magicWord_succ, Pi.mul_apply, magicWord_classicalPermMagicUnitary]
    change (if j 0 = σ.1 (i 0) then (1 : ℂ) else 0) *
      (if Fin.tail j = σ.1 ∘ Fin.tail i then 1 else 0) = _
    have hiff : (j 0 = σ.1 (i 0) ∧ Fin.tail j = σ.1 ∘ Fin.tail i) ↔ j = σ.1 ∘ i := by
      refine ⟨fun ⟨h0, ht⟩ ↦ ?_, fun h ↦ ⟨congrFun h 0, funext fun r ↦ congrFun h r.succ⟩⟩
      funext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact h0
      · exact congrFun ht r'
    by_cases h0 : j 0 = σ.1 (i 0)
    · by_cases ht : Fin.tail j = σ.1 ∘ Fin.tail i
      · rw [ite_true_of h0, ite_true_of ht, ite_true_of (hiff.mp ⟨h0, ht⟩), mul_one]
      · rw [ite_true_of h0, ite_false_of ht, ite_false_of (fun h ↦ ht (hiff.mpr h).2), mul_zero]
    · rw [ite_false_of h0, ite_false_of (fun h ↦ h0 (hiff.mpr h).1), zero_mul]

/-- **Classical finite permutation group correspondence**: for any
`G : Subgroup (Equiv.Perm (Fin N))`,
`x ∈ spinCoactionFixedSubmodule (classicalPermMagicUnitary G) k` iff `x` is invariant under the
diagonal action of every `σ ∈ G` (`∀ σ ∈ G, x (σ ∘ i) = x i`). -/
theorem spinCoactionFixedSubmodule_classicalPermMagicUnitary {N : ℕ}
    (G : Subgroup (Equiv.Perm (Fin N))) (k : ℕ) (x : SpinBox N k) :
    x ∈ spinCoactionFixedSubmodule (classicalPermMagicUnitary G) k ↔
      ∀ σ ∈ G, ∀ i : Fin k → Fin N, x (σ ∘ i) = x i := by
  rw [mem_spinCoactionFixedSubmodule_iff]
  have heval : ∀ (j : Fin k → Fin N) (σ : G),
      spinCoaction (classicalPermMagicUnitary G) k x j σ = x (σ.1.symm ∘ j) := by
    intro j σ
    rw [spinCoaction_apply, Finset.sum_apply σ univ]
    have hterm : ∀ i : Fin k → Fin N,
        (algebraMap ℂ (G → ℂ) (x i) * magicWord (classicalPermMagicUnitary G) j i) σ =
          x i * magicWord (classicalPermMagicUnitary G) j i σ := fun _ ↦ rfl
    simp_rw [hterm, magicWord_classicalPermMagicUnitary]
    rw [Fintype.sum_eq_single (σ.1.symm ∘ j)]
    · have heq : j = σ.1 ∘ (σ.1.symm ∘ j) := by
        funext r
        simp
      rw [ite_true_of heq, mul_one]
    · intro i hi
      have hne : j ≠ σ.1 ∘ i := fun h ↦ hi (by
        funext r
        simp [congrFun h r])
      rw [ite_false_of hne, mul_zero]
  constructor
  · intro hx σ hσ i
    let g : G := ⟨σ⁻¹, G.inv_mem hσ⟩
    have hg := congrFun (hx i) g
    rw [heval i g] at hg
    have hcomp : g.1.symm ∘ i = σ ∘ i := by
      funext r
      change σ.symm.symm (i r) = σ (i r)
      exact Equiv.symm_symm_apply σ (i r)
    rwa [hcomp] at hg
  · intro hinv j
    ext σ
    rw [heval j σ]
    have hcomp : σ.1.symm ∘ j = (σ.1⁻¹ : Equiv.Perm (Fin N)) ∘ j := rfl
    rw [hcomp]
    exact hinv (σ.1⁻¹ : Equiv.Perm (Fin N)) (G.inv_mem σ.2) j

/-- Canonical $2$-box $\xi_d \in \mathcal{S}_N(2)$ associated to `d : Matrix (Fin N) (Fin N) ℂ`:
`spin2Box d i = d (i 0) (i 1)`. -/
def spin2Box {N : ℕ} (d : Matrix (Fin N) (Fin N) ℂ) : SpinBox N 2 :=
  fun i ↦ d (i 0) (i 1)

/-- Definitional formula for `PlanarAlgebra.spin2Box`. -/
@[simp, grind =]
theorem spin2Box_apply {N : ℕ} (d : Matrix (Fin N) (Fin N) ℂ) (i : Fin 2 → Fin N) :
    spin2Box d i = d (i 0) (i 1) := by
  rfl

/-- **$2$-box Frobenius commutation theorem**: for any matrix `d : Matrix (Fin N) (Fin N) ℂ` and any
magic unitary `u : Matrix (Fin N) (Fin N) A`, `spin2Box d ∈ spinCoactionFixedSubmodule u 2`
**if and only if** `u` commutes with `d`
(`u * d.map (algebraMap ℂ A) = d.map (algebraMap ℂ A) * u`). -/
theorem spin2Box_mem_spinCoactionFixedSubmodule_iff {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] {u : Matrix (Fin N) (Fin N) A} (hu : u.IsMagicUnitary)
    (d : Matrix (Fin N) (Fin N) ℂ) :
    spin2Box d ∈ spinCoactionFixedSubmodule u 2 ↔
      u * d.map (algebraMap ℂ A) = d.map (algebraMap ℂ A) * u := by
  let dA : Matrix (Fin N) (Fin N) A := d.map (algebraMap ℂ A)
  have htr_conj : u.transpose = u.conjTranspose := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.conjTranspose_apply,
      (hu.isStarProjection_entry b a).isSelfAdjoint.star_eq]
  have huut : u * u.transpose = 1 := htr_conj ▸ hu.mul_conjTranspose
  have hutu : u.transpose * u = 1 := htr_conj ▸ hu.conjTranspose_mul
  have hcoact : ∀ k l : Fin N,
      spinCoaction u 2 (spin2Box d) ![k, l] = (u * dA * u.transpose) k l := by
    intro k l
    rw [spinCoaction_apply, sum_fin_two]
    simp_rw [spin2Box_apply, magicWord_two]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    refine sum_congr rfl fun a _ ↦ ?_
    dsimp only [dA, Matrix.map_apply]
    change algebraMap ℂ A (d a b) * (u k a * u l b) = _
    rw [← mul_assoc, ← Algebra.commutes (d a b) (u k a)]
  rw [mem_spinCoactionFixedSubmodule_iff]
  constructor
  · intro hfix
    have hconj : u * dA * u.transpose = dA := by
      ext k l
      rw [← hcoact k l, hfix ![k, l]]
      rfl
    calc u * dA = u * dA * (u.transpose * u) := by rw [hutu, mul_one]
      _ = (u * dA * u.transpose) * u := by simp [Matrix.mul_assoc]
      _ = dA * u := by rw [hconj]
  · intro hcomm j
    have hj : j = ![j 0, j 1] := by
      funext r
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rfl
      · rfl
    rw [hj, hcoact (j 0) (j 1)]
    have hconj : u * dA * u.transpose = dA := by
      rw [hcomm, Matrix.mul_assoc, huut, mul_one]
    rw [hconj]
    rfl

private theorem mem_iInf₂_submodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    {α : Sort*} {p : α → Prop} {S : ∀ a, p a → Submodule ℂ V} {v : V} :
    (v ∈ ⨅ (a : α) (ha : p a), S a ha) ↔ ∀ a (ha : p a), v ∈ S a ha := by
  rw [Submodule.mem_iInf]
  exact forall_congr' fun a ↦ Submodule.mem_iInf _

/-- Smallest planar $*$-subalgebra of $\mathcal{S}_N$ containing the $2$-box `spin2Box d` (the
planar algebra associated to the quantum symmetry group $G^+(X) = \langle d u = u d \rangle$). -/
noncomputable def spinPlanarGeneratedBy2Box {N : ℕ} (d : Matrix (Fin N) (Fin N) ℂ) :
    SpinPlanarSubalgebra N where
  space k := ⨅ (Q : SpinPlanarSubalgebra N) (_ : spin2Box d ∈ Q.space 2), Q.space k
  unit0_mem := mem_iInf₂_submodule.mpr fun Q _ ↦ Q.unit0_mem
  unit2_mem := mem_iInf₂_submodule.mpr fun Q _ ↦ Q.unit2_mem
  boxProduct_mem hx hy := mem_iInf₂_submodule.mpr fun Q hd ↦
    Q.boxProduct_mem (mem_iInf₂_submodule.mp hx Q hd) (mem_iInf₂_submodule.mp hy Q hd)
  star_mem hx := mem_iInf₂_submodule.mpr fun Q hd ↦
    Q.star_mem (mem_iInf₂_submodule.mp hx Q hd)
  tangle_mem := fun {_ _} T {_} hx ↦ mem_iInf₂_submodule.mpr fun Q hd ↦
    Q.tangle_mem T (mem_iInf₂_submodule.mp hx Q hd)

/-- `spin2Box d` belongs to `(spinPlanarGeneratedBy2Box d).space 2`. -/
theorem spin2Box_mem_spinPlanarGeneratedBy2Box {N : ℕ} (d : Matrix (Fin N) (Fin N) ℂ) :
    spin2Box d ∈ (spinPlanarGeneratedBy2Box d).space 2 :=
  mem_iInf₂_submodule.mpr fun _ hd ↦ hd

/-- **Universal property of `spinPlanarGeneratedBy2Box d`**: for any magic unitary `u`,
`spinPlanarGeneratedBy2Box d ≤ spinCoactionPlanarSubalgebra hu` **iff** `u` commutes with `d`. -/
theorem spinPlanarGeneratedBy2Box_le_iff {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {u : Matrix (Fin N) (Fin N) A} (hu : u.IsMagicUnitary) (d : Matrix (Fin N) (Fin N) ℂ) :
    spinPlanarGeneratedBy2Box d ≤ spinCoactionPlanarSubalgebra hu ↔
      u * d.map (algebraMap ℂ A) = d.map (algebraMap ℂ A) * u := by
  rw [← spin2Box_mem_spinCoactionFixedSubmodule_iff hu d]
  refine ⟨fun hle ↦ hle 2 (spin2Box_mem_spinPlanarGeneratedBy2Box d), fun hd k x hx ↦ ?_⟩
  exact mem_iInf₂_submodule.mp hx (spinCoactionPlanarSubalgebra hu) hd

/-- **Banica's spin planar algebra Tannakian reconstruction theorem**
(Banica, *Commun. Math. Phys.* **258** (2005), 159–204, Theorem 3.1, and Woronowicz, *Invent. Math.*
**93** (1988), 35–76): for every `N ≥ 1` and every `Q : SpinPlanarSubalgebra N`
of $\mathcal{S}_N$, there exists a magic unitary `u` over $\mathcal{B}(\ell^2(\mathbb{N}))$ whose
fixed-point spin planar subalgebra equals `Q`. -/
theorem banica_spinPlanarSubalgebra_realization {N : ℕ} (hN : 1 ≤ N)
    (Q : SpinPlanarSubalgebra N) :
    ∃ (u : Matrix (Fin N) (Fin N) (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (hu : u.IsMagicUnitary),
      spinCoactionPlanarSubalgebra (u := u) hu = Q := by
  have _hN := hN
  obtain ⟨u, hu, hfix⟩ := exists_magicUnitary_l2_fixedSpace_eq Q
  refine ⟨u, hu, ?_⟩
  apply le_antisymm
  · intro k x hx
    rw [spinCoactionPlanarSubalgebra_space, mem_spinCoactionFixedSubmodule_iff] at hx
    refine (hfix k x).mp fun j ↦ ?_
    simpa only [spinCoaction_apply, magicWord_eq_list_prod] using hx j
  · intro k x hx
    rw [spinCoactionPlanarSubalgebra_space, mem_spinCoactionFixedSubmodule_iff]
    intro j
    simpa only [spinCoaction_apply, magicWord_eq_list_prod] using (hfix k x).mpr hx j

end QuantumPermutationSpinDuality

end PlanarAlgebra
