module

public import PaperLib.AlgebraicTopology.Equivariant.CyclicRep.PlaneRep

/-!
# The $p$-Local Virtual Representation Group `CyclicPLocalRep k` and Bridge from $RO(C_{p^k})$

This module constructs the canonical $p$-local virtual representation group `CyclicPLocalRep k`
of $C_{p^k}$ ($p$ odd prime), equipped with generators `one`, `lam`, `lamNat`, regular and reduced
regular classes `reg` and `redReg`, partial sums `sumLam`, fixed-point and total dimensions
`fixedDim` and `dim`, effectiveness `IsEffective`, subrepresentation partial order, and subgroup
restriction `res`. It establishes the canonical surjective additive homomorphism
`toCyclicPLocalRep : repRing ℝ (Multiplicative (ZMod (p ^ k))) →+ CyclicPLocalRep k` with section
`fromCyclicPLocalRep`, proves the $p$-adic valuation criterion for rotation representations and
periodicity/bounds for `sumLam`, and provides concrete `[Nontrivial]` witnesses on $C_9$.

## Main declarations

- **Algebraic structure and generators**: `AlgebraicTopology.CyclicPLocalRep`,
  `AlgebraicTopology.CyclicPLocalRep.one`, `AlgebraicTopology.CyclicPLocalRep.lam`,
  `AlgebraicTopology.CyclicPLocalRep.lamNat`, `AlgebraicTopology.CyclicPLocalRep.reg`,
  `AlgebraicTopology.CyclicPLocalRep.redReg`, and `AlgebraicTopology.CyclicPLocalRep.sumLam`.
- **Dimensions, effectiveness, order, and restriction**:
  `AlgebraicTopology.CyclicPLocalRep.fixedDim`, `AlgebraicTopology.CyclicPLocalRep.dim`,
  `AlgebraicTopology.CyclicPLocalRep.IsEffective`, `AlgebraicTopology.CyclicPLocalRep.res`, and
  `AlgebraicTopology.CyclicPLocalRep.res_reg`.
- **Bridge from $RO(C_{p^k})$ and periodicity**: `AlgebraicTopology.toCyclicPLocalRep`,
  `AlgebraicTopology.fromCyclicPLocalRep`, `AlgebraicTopology.toCyclicPLocalRep_surjective`,
  `AlgebraicTopology.toCyclicPLocalRep_cyclicPlaneRep_eq_iff`,
  `AlgebraicTopology.toCyclicPLocalRep_repRingRes`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_pow`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_add_pow`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_half_pred`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_pow_sub_one`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_le_two_smul_redReg`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_add_mul_pow`,
  `AlgebraicTopology.CyclicPLocalRep.sumLam_lt_p`,
  `AlgebraicTopology.CyclicPLocalRep.IsSupportedBelow`, and
  `AlgebraicTopology.CyclicPLocalRep.rotWeight`.
- **Concrete `[Nontrivial]` $C_9$ witnesses**: `AlgebraicTopology.reg_three_two_eq`,
  `AlgebraicTopology.dim_reg_three_two`, `AlgebraicTopology.fixedDim_reg_three_two`, and
  `AlgebraicTopology.exists_nontrivial_cyclicPLocalRep_witness`.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace AlgebraicTopology

/-! ### 1. The $p$-Local Virtual Representation Group `CyclicPLocalRep k` -/

/-- The $p$-local virtual representation group of $C_{p^k}$ ($p$ odd prime): formal
$\mathbb{Z}$-linear combinations $c_{\mathrm{triv}} \cdot 1 + \sum_{r < k} c_r \lambda_r$
identifying real rotation representations with the same $p$-adic valuation below $k$. -/
@[ext]
structure CyclicPLocalRep (k : ℕ) where
  /-- Multiplicity of the one-dimensional trivial representation $1$. -/
  trivCoeff : ℤ
  /-- Multiplicity of the two-dimensional rotation representation $\lambda_r = \lambda(p^r)$. -/
  rotCoeff : Fin k → ℤ

namespace CyclicPLocalRep

private lemma fin_filter_sum_sub {k m : ℕ} (hm : m ≤ k) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m ≤ r.1), (g r.1 - g (r.1 + 1)) = g m - g k := by
  have hreidx : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m ≤ r.1), (g r.1 - g (r.1 + 1)) =
      ∑ i ∈ Finset.range (k - m), (g (k - (i + 1)) - g (k - i)) :=
    Finset.sum_bij (fun r _ ↦ k - 1 - r.1)
      (fun r hr ↦ Finset.mem_range.mpr (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega))
      (fun _ _ _ _ heq ↦ by ext; omega)
      (fun i hi ↦ ⟨⟨k - 1 - i, by rw [Finset.mem_range] at hi; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           rw [Finset.mem_range] at hi; omega,
        by dsimp only; rw [Finset.mem_range] at hi; omega⟩)
      fun r _ ↦ by
        rw [show k - (k - 1 - r.1 + 1) = r.1 by omega, show k - (k - 1 - r.1) = r.1 + 1 by omega]
  rw [hreidx, Finset.sum_range_sub (fun i ↦ g (k - i)), show k - (k - m) = m by omega, Nat.sub_zero]

private lemma pow_sub_pred_mul_sub_one {p k r : ℕ} (hp : 1 ≤ p) (hr : r < k) :
    p ^ (k - 1 - r) * (p - 1) + p ^ (k - (r + 1)) = p ^ (k - r) := by
  rw [show k - r = (k - 1 - r) + 1 by omega, show k - (r + 1) = k - 1 - r by omega, pow_succ]
  calc p ^ (k - 1 - r) * (p - 1) + p ^ (k - 1 - r) = p ^ (k - 1 - r) * ((p - 1) + 1) := by ring
    _ = p ^ (k - 1 - r) * p := by rw [Nat.sub_add_cancel hp]

section Algebra

variable {k : ℕ}

/-- Zero element of `CyclicPLocalRep k`. -/
instance instZero : Zero (CyclicPLocalRep k) := ⟨⟨0, 0⟩⟩

/-- Pointwise addition on `CyclicPLocalRep k`. -/
instance instAdd : Add (CyclicPLocalRep k) :=
  ⟨fun V W ↦ ⟨V.trivCoeff + W.trivCoeff, V.rotCoeff + W.rotCoeff⟩⟩

/-- Pointwise negation on `CyclicPLocalRep k`. -/
instance instNeg : Neg (CyclicPLocalRep k) := ⟨fun V ↦ ⟨-V.trivCoeff, -V.rotCoeff⟩⟩

/-- Pointwise subtraction on `CyclicPLocalRep k`. -/
instance instSub : Sub (CyclicPLocalRep k) :=
  ⟨fun V W ↦ ⟨V.trivCoeff - W.trivCoeff, V.rotCoeff - W.rotCoeff⟩⟩

/-- Natural-number scalar multiplication on `CyclicPLocalRep k`. -/
instance instSMulNat : SMul ℕ (CyclicPLocalRep k) := ⟨fun n V ↦ ⟨n • V.trivCoeff, n • V.rotCoeff⟩⟩

/-- Integer scalar multiplication on `CyclicPLocalRep k`. -/
instance instSMulInt : SMul ℤ (CyclicPLocalRep k) := ⟨fun n V ↦ ⟨n • V.trivCoeff, n • V.rotCoeff⟩⟩

@[simp, grind =] lemma zero_trivCoeff : (0 : CyclicPLocalRep k).trivCoeff = 0 := rfl

@[simp, grind =] lemma zero_rotCoeff (r : Fin k) : (0 : CyclicPLocalRep k).rotCoeff r = 0 := rfl

@[simp, grind =] lemma add_trivCoeff (V W : CyclicPLocalRep k) :
    (V + W).trivCoeff = V.trivCoeff + W.trivCoeff := rfl

@[simp, grind =] lemma add_rotCoeff (V W : CyclicPLocalRep k) (r : Fin k) :
    (V + W).rotCoeff r = V.rotCoeff r + W.rotCoeff r := rfl

@[simp, grind =] lemma neg_trivCoeff (V : CyclicPLocalRep k) : (-V).trivCoeff = -V.trivCoeff := rfl

@[simp, grind =] lemma neg_rotCoeff (V : CyclicPLocalRep k) (r : Fin k) :
    (-V).rotCoeff r = -V.rotCoeff r := rfl

@[simp, grind =] lemma sub_trivCoeff (V W : CyclicPLocalRep k) :
    (V - W).trivCoeff = V.trivCoeff - W.trivCoeff := rfl

@[simp, grind =] lemma sub_rotCoeff (V W : CyclicPLocalRep k) (r : Fin k) :
    (V - W).rotCoeff r = V.rotCoeff r - W.rotCoeff r := rfl

@[simp, grind =] lemma nsmul_trivCoeff (n : ℕ) (V : CyclicPLocalRep k) :
    (n • V).trivCoeff = (n : ℤ) * V.trivCoeff := by
  change n • V.trivCoeff = (n : ℤ) * V.trivCoeff; simp

@[simp, grind =] lemma nsmul_rotCoeff (n : ℕ) (V : CyclicPLocalRep k) (r : Fin k) :
    (n • V).rotCoeff r = (n : ℤ) * V.rotCoeff r := by
  change n • V.rotCoeff r = (n : ℤ) * V.rotCoeff r; simp

@[simp, grind =] lemma zsmul_trivCoeff (n : ℤ) (V : CyclicPLocalRep k) :
    (n • V).trivCoeff = n * V.trivCoeff := rfl

@[simp, grind =] lemma zsmul_rotCoeff (n : ℤ) (V : CyclicPLocalRep k) (r : Fin k) :
    (n • V).rotCoeff r = n * V.rotCoeff r := rfl

/-- Additive commutative group structure on `CyclicPLocalRep k`. -/
instance instAddCommGroup : AddCommGroup (CyclicPLocalRep k) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_mul]
  zsmul_neg' _ _ := by ext <;> simp [Int.negSucc_eq, add_mul]

@[simp] lemma finset_sum_trivCoeff {ι : Type*} (s : Finset ι) (f : ι → CyclicPLocalRep k) :
    (∑ i ∈ s, f i).trivCoeff = ∑ i ∈ s, (f i).trivCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma finset_sum_rotCoeff {ι : Type*} (s : Finset ι) (f : ι → CyclicPLocalRep k)
    (r : Fin k) :
    (∑ i ∈ s, f i).rotCoeff r = ∑ i ∈ s, (f i).rotCoeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The trivial one-dimensional representation $1 \in \mathrm{CyclicPLocalRep}\ k$. -/
def one : CyclicPLocalRep k := ⟨1, 0⟩

lemma one_def : (one : CyclicPLocalRep k) = ⟨1, 0⟩ := rfl

@[simp, grind =] lemma one_trivCoeff : (one : CyclicPLocalRep k).trivCoeff = 1 := rfl

@[simp, grind =] lemma one_rotCoeff (r : Fin k) : (one : CyclicPLocalRep k).rotCoeff r = 0 := rfl

/-- `CyclicPLocalRep k` is nontrivial for every `k` since `0 ≠ one`. -/
instance instNontrivial : Nontrivial (CyclicPLocalRep k) :=
  ⟨⟨0, one, fun h ↦ by simpa using congrArg trivCoeff h⟩⟩

/-- The basic two-dimensional rotation representation $\lambda_r = \lambda(p^r)$ for $r < k$. -/
def lam (r : Fin k) : CyclicPLocalRep k := ⟨0, fun s ↦ if s = r then 1 else 0⟩

lemma lam_def (r : Fin k) : lam r = ⟨0, fun s ↦ if s = r then 1 else 0⟩ := rfl

@[simp, grind =] lemma lam_trivCoeff (r : Fin k) : (lam r).trivCoeff = 0 := rfl

@[simp, grind =] lemma lam_rotCoeff (r s : Fin k) :
    (lam r).rotCoeff s = if s = r then 1 else 0 := rfl

/-- Rotation representation indexed by `r : ℕ`: $\lambda_r$ for $r < k$ and $2 \cdot 1$ for
$k \le r$. -/
def lamNat (k r : ℕ) : CyclicPLocalRep k := if h : r < k then lam ⟨r, h⟩ else 2 • one

lemma lamNat_def (k r : ℕ) : lamNat k r = if h : r < k then lam ⟨r, h⟩ else 2 • one := rfl

@[simp] lemma lamNat_of_lt {r : ℕ} (hr : r < k) : lamNat k r = lam ⟨r, hr⟩ := by simp [lamNat, hr]

@[simp] lemma lamNat_of_le {r : ℕ} (hr : k ≤ r) : lamNat k r = 2 • one := by simp [lamNat, hr]

/-- Every element of `CyclicPLocalRep k` decomposes uniquely on the basis $\{1, \lambda_r\}$. -/
theorem eq_triv_add_sum_lam (V : CyclicPLocalRep k) :
    V = V.trivCoeff • one + ∑ r : Fin k, V.rotCoeff r • lam r := by
  ext s <;> simp

/-- Equality criterion for `lamNat`: `lamNat k r₁ = lamNat k r₂ ↔ min r₁ k = min r₂ k`. -/
theorem lamNat_eq_iff (k r₁ r₂ : ℕ) : lamNat k r₁ = lamNat k r₂ ↔ min r₁ k = min r₂ k := by
  by_cases h₁ : r₁ < k <;> by_cases h₂ : r₂ < k
  · simp only [lamNat_of_lt h₁, lamNat_of_lt h₂, min_eq_left h₁.le, min_eq_left h₂.le]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have h0 := congrArg (fun V : CyclicPLocalRep k ↦ V.rotCoeff ⟨r₁, h₁⟩) h
    simp only [lam_rotCoeff, ite_true] at h0
    by_contra hne
    simp [show (⟨r₁, h₁⟩ : Fin k) ≠ ⟨r₂, h₂⟩ from fun he ↦ hne (congrArg Fin.val he)] at h0
  · simp only [lamNat_of_lt h₁, lamNat_of_le (not_lt.mp h₂), min_eq_left h₁.le,
      min_eq_right (not_lt.mp h₂)]
    exact ⟨fun h ↦ by have := congrArg trivCoeff h; simp at this, fun h ↦ by omega⟩
  · simp only [lamNat_of_le (not_lt.mp h₁), lamNat_of_lt h₂, min_eq_right (not_lt.mp h₁),
      min_eq_left h₂.le]
    exact ⟨fun h ↦ by have := congrArg trivCoeff h; simp at this, fun h ↦ by omega⟩
  · simp only [lamNat_of_le (not_lt.mp h₁), lamNat_of_le (not_lt.mp h₂),
      min_eq_right (not_lt.mp h₁), min_eq_right (not_lt.mp h₂)]

/-- The $p$-local regular representation
$\rho_{p^k} = 1 + \sum_{r=0}^{k-1} \frac{p^{k-1-r}(p-1)}{2} \lambda_r$. -/
def reg (p k : ℕ) : CyclicPLocalRep k :=
  ⟨1, fun r ↦ ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ)⟩

lemma reg_def (p k : ℕ) :
    reg p k = ⟨1, fun r ↦ ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ)⟩ := rfl

@[simp, grind =] lemma reg_trivCoeff (p k : ℕ) : (reg p k).trivCoeff = 1 := rfl

@[simp, grind =] lemma reg_rotCoeff (p k : ℕ) (r : Fin k) :
    (reg p k).rotCoeff r = ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) := rfl

/-- Explicit basis expansion of `reg p k` in terms of `one` and `lam`. -/
theorem reg_eq_one_add_sum_lam (p k : ℕ) :
    reg p k = one + ∑ r : Fin k, ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) • lam r := by
  simpa using eq_triv_add_sum_lam (reg p k)

/-- The reduced regular representation $\overline{\rho}_{p^k} = \rho_{p^k} - 1$. -/
def redReg (p k : ℕ) : CyclicPLocalRep k := reg p k - one

lemma redReg_def (p k : ℕ) : redReg p k = reg p k - one := rfl

@[simp, grind =] lemma redReg_trivCoeff (p k : ℕ) : (redReg p k).trivCoeff = 0 := by simp [redReg]

@[simp, grind =] lemma redReg_rotCoeff (p k : ℕ) (r : Fin k) :
    (redReg p k).rotCoeff r = ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) := by simp [redReg]

/-- Partial sum $\bigoplus_{i=1}^{\ell} \lambda(i)$ in `CyclicPLocalRep k`. -/
noncomputable def sumLam (p k ℓ : ℕ) : CyclicPLocalRep k :=
  ∑ i ∈ Finset.Icc 1 ℓ, lamNat k (multiplicity p i)

lemma sumLam_def (p k ℓ : ℕ) :
    sumLam p k ℓ = ∑ i ∈ Finset.Icc 1 ℓ, lamNat k (multiplicity p i) := rfl

@[simp] lemma sumLam_zero (p k : ℕ) : sumLam p k 0 = 0 := by simp [sumLam]

/-- Step recurrence for `sumLam` at `ℓ + 1`. -/
theorem sumLam_succ (p k ℓ : ℕ) :
    sumLam p k (ℓ + 1) = sumLam p k ℓ + lamNat k (multiplicity p (ℓ + 1)) := by
  rw [sumLam, show Finset.Icc 1 (ℓ + 1) = insert (ℓ + 1) (Finset.Icc 1 ℓ) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm, sumLam]

end Algebra

section DimOrderRes

variable {k : ℕ}

/-- Fixed-point dimension $\dim V^{C_{p^m}} = c_{\mathrm{triv}} + 2 \sum_{r \ge m} c_r$. -/
def fixedDim (k m : ℕ) : CyclicPLocalRep k →+ ℤ where
  toFun V := V.trivCoeff + 2 * ∑ r : Fin k with m ≤ r.1, V.rotCoeff r
  map_zero' := by simp
  map_add' _ _ := by simp only [add_trivCoeff, add_rotCoeff, Finset.sum_add_distrib]; ring

lemma fixedDim_def (k m : ℕ) (V : CyclicPLocalRep k) :
    fixedDim k m V = V.trivCoeff + 2 * ∑ r : Fin k with m ≤ r.1, V.rotCoeff r := rfl

/-- Total virtual dimension $\dim V = c_{\mathrm{triv}} + 2 \sum_{r < k} c_r$. -/
def dim (k : ℕ) : CyclicPLocalRep k →+ ℤ := fixedDim k 0

lemma dim_def (k : ℕ) (V : CyclicPLocalRep k) :
    dim k V = V.trivCoeff + 2 * ∑ r : Fin k, V.rotCoeff r := by
  change V.trivCoeff + 2 * ∑ r : Fin k with 0 ≤ r.1, V.rotCoeff r = _
  congr 2; exact Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl

@[simp] lemma fixedDim_of_ge {m : ℕ} (hm : k ≤ m) (V : CyclicPLocalRep k) :
    fixedDim k m V = V.trivCoeff := by
  rw [fixedDim_def, show (Finset.univ.filter fun r : Fin k ↦ m ≤ r.1) = ∅ by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega]
  simp

@[simp] lemma fixedDim_one (k m : ℕ) : fixedDim k m (one : CyclicPLocalRep k) = 1 := by
  simp [fixedDim_def]

@[simp] lemma dim_one (k : ℕ) : dim k (one : CyclicPLocalRep k) = 1 := fixedDim_one k 0

@[simp] lemma fixedDim_lam (m : ℕ) (r : Fin k) :
    fixedDim k m (lam r) = if m ≤ r.1 then 2 else 0 := by
  rw [fixedDim_def, lam_trivCoeff, zero_add]
  simp_rw [lam_rotCoeff]; rw [Finset.sum_ite_eq']
  by_cases h : m ≤ r.1 <;> simp [h]

@[simp] lemma dim_lam (r : Fin k) : dim k (lam r) = 2 := by
  change fixedDim k 0 (lam r) = 2; simp

/-- Subgroup fixed-point dimension of `lamNat k r` at level $m \le k$. -/
theorem fixedDim_lamNat {m : ℕ} (hm : m ≤ k) (r : ℕ) :
    fixedDim k m (lamNat k r) = if m ≤ r then 2 else 0 := by
  by_cases hr : r < k
  · rw [lamNat_of_lt hr, fixedDim_lam]
  · rw [lamNat_of_le (not_lt.mp hr), map_nsmul, fixedDim_one]; simp [show m ≤ r by omega]

@[simp] lemma dim_lamNat (k r : ℕ) : dim k (lamNat k r) = 2 := by
  simpa [dim] using fixedDim_lamNat (k := k) (Nat.zero_le k) r

@[simp] lemma dim_sumLam (p k ℓ : ℕ) : dim k (sumLam p k ℓ) = 2 * (ℓ : ℤ) := by
  rw [sumLam, map_sum]
  simp only [dim_lamNat, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-- Fixed-point dimension of `reg p k` at $C_{p^m}$ for odd $p$ and $m \le k$ is $p^{k-m}$. -/
theorem fixedDim_reg {p k m : ℕ} (hp : Odd p) (hm : m ≤ k) :
    fixedDim k m (reg p k) = ((p ^ (k - m) : ℕ) : ℤ) := by
  rw [fixedDim_def, reg_trivCoeff, Finset.mul_sum]
  have hp_pos : 1 ≤ p := by rcases hp with ⟨t, rfl⟩; omega
  have heven : 2 ∣ p - 1 := by rcases hp with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  have hterm (r : Fin k) :
      2 * ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) =
        ((p ^ (k - r.1) : ℕ) : ℤ) - ((p ^ (k - (r.1 + 1)) : ℕ) : ℤ) := by
    have hmul : 2 * (p ^ (k - 1 - r.1) * (p - 1) / 2) = p ^ (k - 1 - r.1) * (p - 1) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right heven _)
    have hcast : (2 : ℤ) * ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) +
        ((p ^ (k - (r.1 + 1)) : ℕ) : ℤ) = ((p ^ (k - r.1) : ℕ) : ℤ) := by
      exact_mod_cast (hmul.symm ▸ pow_sub_pred_mul_sub_one hp_pos r.2)
    omega
  simp_rw [reg_rotCoeff, hterm]
  rw [fin_filter_sum_sub hm (fun i ↦ ((p ^ (k - i) : ℕ) : ℤ)), Nat.sub_self, pow_zero]
  simp

@[simp] theorem dim_reg {p k : ℕ} (hp : Odd p) : dim k (reg p k) = ((p ^ k : ℕ) : ℤ) := by
  simpa [dim] using fixedDim_reg hp (Nat.zero_le k)

@[simp] theorem dim_redReg {p k : ℕ} (hp : Odd p) : dim k (redReg p k) = ((p ^ k : ℕ) : ℤ) - 1 := by
  rw [redReg, map_sub, dim_reg hp, dim_one]

/-- A $p$-local virtual representation is effective when all coefficients are nonnegative. -/
def IsEffective (V : CyclicPLocalRep k) : Prop :=
  0 ≤ V.trivCoeff ∧ ∀ r : Fin k, 0 ≤ V.rotCoeff r

@[grind =] lemma isEffective_iff (V : CyclicPLocalRep k) :
    V.IsEffective ↔ 0 ≤ V.trivCoeff ∧ ∀ r : Fin k, 0 ≤ V.rotCoeff r := Iff.rfl

/-- Subrepresentation partial order on `CyclicPLocalRep k`: $V \le W$ iff $W - V$ is effective. -/
instance instPartialOrder : PartialOrder (CyclicPLocalRep k) where
  le V W := V.trivCoeff ≤ W.trivCoeff ∧ ∀ r : Fin k, V.rotCoeff r ≤ W.rotCoeff r
  le_refl _ := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun r ↦ (h₁.2 r).trans (h₂.2 r)⟩
  le_antisymm _ _ h₁ h₂ := by
    ext r
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm (h₁.2 r) (h₂.2 r)

lemma le_iff (V W : CyclicPLocalRep k) :
    V ≤ W ↔ V.trivCoeff ≤ W.trivCoeff ∧ ∀ r : Fin k, V.rotCoeff r ≤ W.rotCoeff r := Iff.rfl

/-- `V ≤ W` holds iff `W - V` is effective. -/
theorem le_iff_isEffective_sub (V W : CyclicPLocalRep k) : V ≤ W ↔ (W - V).IsEffective := by
  simp only [le_iff, isEffective_iff, sub_trivCoeff, sub_rotCoeff, sub_nonneg]

@[simp] theorem zero_le_iff_isEffective (V : CyclicPLocalRep k) : 0 ≤ V ↔ V.IsEffective := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `CyclicPLocalRep k`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CyclicPLocalRep k) where
  add_le_add_left _ _ h c :=
    ⟨Int.add_le_add_right h.1 c.trivCoeff, fun r ↦ Int.add_le_add_right (h.2 r) (c.rotCoeff r)⟩

@[simp] lemma isEffective_zero : (0 : CyclicPLocalRep k).IsEffective := ⟨le_rfl, fun _ ↦ le_rfl⟩

@[simp] lemma isEffective_one : (one : CyclicPLocalRep k).IsEffective :=
  ⟨zero_le_one, fun _ ↦ le_rfl⟩

@[simp] lemma isEffective_lam (r : Fin k) : (lam r).IsEffective :=
  ⟨le_rfl, fun s ↦ by simp only [lam_rotCoeff]; split_ifs <;> omega⟩

@[simp] lemma isEffective_lamNat (k r : ℕ) : (lamNat k r).IsEffective := by
  by_cases h : r < k
  · rw [lamNat_of_lt h]; exact isEffective_lam _
  · rw [lamNat_of_le (not_lt.mp h)]; exact ⟨by simp, fun _ ↦ by simp⟩

@[simp] lemma isEffective_reg (p k : ℕ) : (reg p k).IsEffective :=
  ⟨zero_le_one, fun _ ↦ Int.natCast_nonneg _⟩

@[simp] lemma isEffective_redReg (p k : ℕ) : (redReg p k).IsEffective :=
  ⟨le_rfl, fun _ ↦ Int.natCast_nonneg _⟩

/-- Sums of effective $p$-local virtual representations are effective. -/
theorem IsEffective.add {V W : CyclicPLocalRep k} (hV : V.IsEffective) (hW : W.IsEffective) :
    (V + W).IsEffective :=
  ⟨add_nonneg hV.1 hW.1, fun r ↦ add_nonneg (hV.2 r) (hW.2 r)⟩

/-- Natural-number multiples of effective $p$-local virtual representations are effective. -/
theorem IsEffective.nsmul {V : CyclicPLocalRep k} (hV : V.IsEffective) (n : ℕ) :
    (n • V).IsEffective :=
  ⟨mul_nonneg (Int.natCast_nonneg n) hV.1, fun r ↦ mul_nonneg (Int.natCast_nonneg n) (hV.2 r)⟩

@[simp] lemma isEffective_sumLam (p k ℓ : ℕ) : (sumLam p k ℓ).IsEffective := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [sumLam_succ]; exact ih.add (isEffective_lamNat k _)

/-- Monotonicity of subgroup fixed-point dimension with respect to `≤`. -/
theorem fixedDim_mono (m : ℕ) {V W : CyclicPLocalRep k} (h : V ≤ W) :
    fixedDim k m V ≤ fixedDim k m W := by
  rw [fixedDim_def, fixedDim_def]
  linarith [h.1, Finset.sum_le_sum (s := Finset.univ.filter fun r : Fin k ↦ m ≤ r.1)
    fun r _ ↦ h.2 r]

/-- Monotonicity of total virtual dimension with respect to `≤`. -/
theorem dim_mono {V W : CyclicPLocalRep k} (h : V ≤ W) : dim k V ≤ dim k W := fixedDim_mono 0 h

/-- Effective $p$-local virtual representations have nonnegative subgroup fixed-point dimensions. -/
theorem IsEffective.fixedDim_nonneg {V : CyclicPLocalRep k} (hV : V.IsEffective) (m : ℕ) :
    0 ≤ fixedDim k m V := by
  simpa using fixedDim_mono m ((zero_le_iff_isEffective V).mpr hV)

/-- For an effective representation, fixed-point dimensions are antitone in the subgroup level. -/
theorem IsEffective.fixedDim_antitone {V : CyclicPLocalRep k} (hV : V.IsEffective)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    fixedDim k m₂ V ≤ fixedDim k m₁ V := by
  rw [fixedDim_def, fixedDim_def]
  have hsub : (Finset.univ.filter fun r : Fin k ↦ m₂ ≤ r.1) ⊆
      (Finset.univ.filter fun r : Fin k ↦ m₁ ≤ r.1) := fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hV.2 r]

/-- Monotonicity of partial sums `sumLam p k ℓ` in `ℓ`. -/
theorem sumLam_mono (p k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : sumLam p k ℓ₁ ≤ sumLam p k ℓ₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, sumLam_succ]
    have hnn : 0 ≤ lamNat k (multiplicity p (ℓ₁ + d + 1)) :=
      (zero_le_iff_isEffective _).mpr (isEffective_lamNat _ _)
    exact ih.trans (le_add_of_nonneg_right hnn)

/-- Subgroup restriction `res m hm : CyclicPLocalRep k →+ CyclicPLocalRep m` for $m \le k$:
for $r < m$, $\lambda_r$ restricts to $\lambda_r$, while for $m \le r < k$, $\lambda_r$ restricts
to $2 \cdot 1$ on $C_{p^m}$. -/
def res (m : ℕ) (hm : m ≤ k) : CyclicPLocalRep k →+ CyclicPLocalRep m where
  toFun V := ⟨fixedDim k m V, fun s ↦ V.rotCoeff ⟨s.1, s.2.trans_le hm⟩⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp, grind =] lemma res_trivCoeff (m : ℕ) (hm : m ≤ k) (V : CyclicPLocalRep k) :
    (res m hm V).trivCoeff = fixedDim k m V := rfl

@[simp, grind =] lemma res_rotCoeff (m : ℕ) (hm : m ≤ k) (V : CyclicPLocalRep k) (s : Fin m) :
    (res m hm V).rotCoeff s = V.rotCoeff ⟨s.1, s.2.trans_le hm⟩ := rfl

@[simp] lemma res_refl (k : ℕ) : res k (le_refl k) = AddMonoidHom.id (CyclicPLocalRep k) := by
  ext V r <;> simp

@[simp] lemma res_comp {m₁ m₂ k : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ k) :
    (res m₁ h₁).comp (res m₂ h₂) = res m₁ (h₁.trans h₂) := by
  ext V s
  · simp only [AddMonoidHom.comp_apply, res_trivCoeff, fixedDim_def, res_rotCoeff]
    have hsplit : (Finset.univ.filter fun r : Fin k ↦ m₁ ≤ r.1) =
        (Finset.univ.filter fun r : Fin k ↦ m₂ ≤ r.1) ∪
          (Finset.univ.filter fun r : Fin k ↦ m₁ ≤ r.1 ∧ r.1 < m₂) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin k ↦ m₂ ≤ r.1)
        (Finset.univ.filter fun r : Fin k ↦ m₁ ≤ r.1 ∧ r.1 < m₂) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hmid : ∑ r ∈ Finset.univ.filter (fun r : Fin m₂ ↦ m₁ ≤ r.1),
          V.rotCoeff ⟨r.1, r.2.trans_le h₂⟩ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m₁ ≤ r.1 ∧ r.1 < m₂), V.rotCoeff r :=
      Finset.sum_bij (fun r _ ↦ ⟨r.1, r.2.trans_le h₂⟩)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨hr, r.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.1, hr.2⟩, by simp [hr.1], rfl⟩)
        fun _ _ ↦ rfl
    rw [hsplit, Finset.sum_union hdisj, ← hmid]; ring
  · simp

@[simp] lemma res_one (m : ℕ) (hm : m ≤ k) : res m hm (one : CyclicPLocalRep k) = one := by
  ext s <;> simp

/-- Restricting $\lambda_r$ to $C_{p^m}$ with $r < m$ gives $\lambda_r$. -/
theorem res_lam_of_lt {m : ℕ} (hm : m ≤ k) {r : Fin k} (hr : r.1 < m) :
    res m hm (lam r) = lam ⟨r.1, hr⟩ := by
  ext s
  · simp [not_le.mpr hr]
  · simp only [res_rotCoeff, lam_rotCoeff]
    by_cases hs : s.1 = r.1
    · simp [(Fin.ext hs : s = ⟨r.1, hr⟩)]
    · simp [show s ≠ ⟨r.1, hr⟩ from fun h ↦ hs (congrArg Fin.val h),
        show (⟨s.1, s.2.trans_le hm⟩ : Fin k) ≠ r from fun h ↦ hs (congrArg Fin.val h)]

/-- Restricting $\lambda_r$ to $C_{p^m}$ with $m \le r$ gives $2 \cdot 1$. -/
theorem res_lam_of_le {m : ℕ} (hm : m ≤ k) {r : Fin k} (hr : m ≤ r.1) :
    res m hm (lam r) = 2 • one := by
  ext s
  · simp [hr]
  · simp only [res_rotCoeff, lam_rotCoeff, nsmul_rotCoeff, one_rotCoeff, mul_zero]
    have hne : (⟨s.1, s.2.trans_le hm⟩ : Fin k) ≠ r := fun h ↦ by
      have hs := congrArg Fin.val h; dsimp at hs; omega
    simp [hne]

@[simp] theorem res_lamNat {m : ℕ} (hm : m ≤ k) (r : ℕ) : res m hm (lamNat k r) = lamNat m r := by
  by_cases hrm : r < m
  · rw [lamNat_of_lt (hrm.trans_le hm), lamNat_of_lt hrm, res_lam_of_lt hm hrm]
  · by_cases hrk : r < k
    · rw [lamNat_of_lt hrk, lamNat_of_le (not_lt.mp hrm), res_lam_of_le hm (not_lt.mp hrm)]
    · rw [lamNat_of_le (not_lt.mp hrk), lamNat_of_le (not_lt.mp hrm), map_nsmul, res_one]

@[simp] theorem res_sumLam (p : ℕ) {m : ℕ} (hm : m ≤ k) (ℓ : ℕ) :
    res m hm (sumLam p k ℓ) = sumLam p m ℓ := by
  rw [sumLam, map_sum, sumLam]
  exact Finset.sum_congr rfl fun i _ ↦ res_lamNat hm (multiplicity p i)

@[simp] theorem fixedDim_res {m₁ m : ℕ} (h₁ : m₁ ≤ m) (h₂ : m ≤ k) (V : CyclicPLocalRep k) :
    fixedDim m m₁ (res m h₂ V) = fixedDim k m₁ V := by
  rw [← res_trivCoeff m₁ h₁, ← AddMonoidHom.comp_apply, res_comp, res_trivCoeff]

@[simp] theorem dim_res {m : ℕ} (hm : m ≤ k) (V : CyclicPLocalRep k) :
    dim m (res m hm V) = dim k V := fixedDim_res (Nat.zero_le m) hm V

/-- Subgroup restriction `res m hm` is monotone with respect to `≤`. -/
theorem res_mono {m : ℕ} (hm : m ≤ k) {V W : CyclicPLocalRep k} (h : V ≤ W) :
    res m hm V ≤ res m hm W := ⟨fixedDim_mono m h, fun s ↦ h.2 ⟨s.1, s.2.trans_le hm⟩⟩

/-- Subgroup restriction preserves effectiveness. -/
theorem IsEffective.res {m : ℕ} (hm : m ≤ k) {V : CyclicPLocalRep k} (hV : V.IsEffective) :
    (res m hm V).IsEffective := ⟨hV.fixedDim_nonneg m, fun s ↦ hV.2 ⟨s.1, s.2.trans_le hm⟩⟩

/-- Restricting $\rho_{p^k}$ to $C_{p^m}$ ($m \le k$, $p$ odd) yields $p^{k-m} \rho_{p^m}$. -/
theorem res_reg {p k m : ℕ} (hp : Odd p) (hm : m ≤ k) :
    res m hm (reg p k) = (p ^ (k - m)) • reg p m := by
  have heven : 2 ∣ p - 1 := by rcases hp with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  ext s
  · simp [fixedDim_reg hp hm]
  · simp only [res_rotCoeff, reg_rotCoeff, nsmul_rotCoeff]
    have hdiv : p ^ (k - 1 - s.1) * (p - 1) / 2 =
        p ^ (k - m) * (p ^ (m - 1 - s.1) * (p - 1) / 2) := by
      rw [show k - 1 - s.1 = (k - m) + (m - 1 - s.1) by omega, pow_add, mul_assoc,
        Nat.mul_div_assoc _ (dvd_mul_of_dvd_right heven _)]
    exact_mod_cast hdiv

end DimOrderRes

end CyclicPLocalRep

/-! ### 2. Canonical Bridge $RO(C_{p^k}) \to+ \mathrm{CyclicPLocalRep}\ k$ and Periodicity -/

section Bridge

/-- Canonical surjective additive homomorphism `RO(C_{p^k}) →+ CyclicPLocalRep k` for an odd
prime $p$, extracting $c_{\mathrm{triv}} = \dim x^{C_{p^k}}$ and
$c_r = \frac{1}{2}(\dim x^{C_{p^r}} - \dim x^{C_{p^{r+1}}})$. -/
noncomputable def toCyclicPLocalRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    repRing ℝ (Multiplicative (ZMod (p ^ k))) →+ CyclicPLocalRep k :=
  have : NeZero p := ⟨hp.ne_zero⟩
  { toFun := fun x ↦
      ⟨repRingFixedDim p (le_refl k) x,
        fun r ↦ (repRingFixedDim p r.2.le x - repRingFixedDim p r.2 x) / 2⟩
    map_zero' := by ext <;> simp
    map_add' := fun x y ↦ by
      ext r
      · simp
      · simp only [CyclicPLocalRep.add_rotCoeff, map_add]
        have hx : (2 : ℤ) ∣ repRingFixedDim p r.2.le x - repRingFixedDim p r.2 x :=
          two_dvd_repRingFixedDim_sub_succ hp hp_odd r.2 x
        rw [← sub_add_sub_comm, Int.add_ediv_of_dvd_left hx] }

lemma toCyclicPLocalRep_trivCoeff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (toCyclicPLocalRep hp hp_odd k x).trivCoeff = repRingFixedDim p (le_refl k) x := rfl

lemma toCyclicPLocalRep_rotCoeff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) (r : Fin k) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (toCyclicPLocalRep hp hp_odd k x).rotCoeff r =
      (repRingFixedDim p r.2.le x - repRingFixedDim p r.2 x) / 2 := rfl

/-- Explicit canonical section `CyclicPLocalRep k →+ RO(C_{p^k})` sending $1 \mapsto [1]$ and
$\lambda_r \mapsto [\lambda(p^r)]$. -/
noncomputable def fromCyclicPLocalRep (p k : ℕ) :
    CyclicPLocalRep k →+ repRing ℝ (Multiplicative (ZMod (p ^ k))) where
  toFun V := V.trivCoeff • SplitK0.of (cyclicTrivRep (p ^ k)) +
    ∑ r : Fin k, V.rotCoeff r • SplitK0.of (cyclicPlaneRep (p ^ k) (p ^ r.1))
  map_zero' := by simp
  map_add' V W := by
    simp only [CyclicPLocalRep.add_trivCoeff, CyclicPLocalRep.add_rotCoeff, add_zsmul,
      Finset.sum_add_distrib]; abel

lemma fromCyclicPLocalRep_def (p k : ℕ) (V : CyclicPLocalRep k) :
    fromCyclicPLocalRep p k V = V.trivCoeff • SplitK0.of (cyclicTrivRep (p ^ k)) +
      ∑ r : Fin k, V.rotCoeff r • SplitK0.of (cyclicPlaneRep (p ^ k) (p ^ r.1)) := rfl

/-- `toCyclicPLocalRep` preserves all subgroup fixed-point dimensions for $m \le k$. -/
@[simp] theorem fixedDim_toCyclicPLocalRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) {m k : ℕ}
    (hm : m ≤ k) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    CyclicPLocalRep.fixedDim k m (toCyclicPLocalRep hp hp_odd k x) =
      repRingFixedDim p hm x := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [CyclicPLocalRep.fixedDim_def, Finset.mul_sum]
  change repRingFixedDim p (le_refl k) x +
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m ≤ r.1),
        2 * ((repRingFixedDim p r.2.le x - repRingFixedDim p r.2 x) / 2) = _
  let g : ℕ → ℤ := fun i ↦ if h : i ≤ k then repRingFixedDim p h x else 0
  have hcongr : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m ≤ r.1),
        2 * ((repRingFixedDim p r.2.le x - repRingFixedDim p r.2 x) / 2) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ m ≤ r.1), (g r.1 - g (r.1 + 1)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [Int.mul_ediv_cancel' (two_dvd_repRingFixedDim_sub_succ hp hp_odd r.2 x)]
      have h1 : r.1 ≤ k := r.2.le
      have h2 : r.1 + 1 ≤ k := r.2
      simp only [g, h1, h2, ↓reduceDIte]
  rw [hcongr, CyclicPLocalRep.fin_filter_sum_sub hm g]
  simp only [g, hm, le_refl k, ↓reduceDIte]; ring

@[simp] theorem dim_toCyclicPLocalRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ)
    (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    CyclicPLocalRep.dim k (toCyclicPLocalRep hp hp_odd k x) =
      repRingRank ℝ (Multiplicative (ZMod (p ^ k))) x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  change CyclicPLocalRep.fixedDim k 0 (toCyclicPLocalRep hp hp_odd k x) = _
  rw [fixedDim_toCyclicPLocalRep hp hp_odd (Nat.zero_le k) x, repRingFixedDim_zero_eq_rank]

@[simp] theorem toCyclicPLocalRep_one {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    toCyclicPLocalRep hp hp_odd k (1 : repRing ℝ (Multiplicative (ZMod (p ^ k)))) =
      CyclicPLocalRep.one := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext r
  · simp [toCyclicPLocalRep_trivCoeff]
  · simp [toCyclicPLocalRep_rotCoeff]

/-- `toCyclicPLocalRep` maps `[cyclicTrivRep (p ^ k)]` to `CyclicPLocalRep.one`. -/
theorem toCyclicPLocalRep_cyclicTrivRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicTrivRep (p ^ k))) = CyclicPLocalRep.one := by
  rw [of_cyclicTrivRep_eq_one, toCyclicPLocalRep_one]

/-- If $p^k \mid i$, then `toCyclicPLocalRep` maps $[\lambda(i)]$ to $2 \cdot 1$. -/
theorem toCyclicPLocalRep_cyclicPlaneRep_of_dvd {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) {i : ℕ} (hi : p ^ k ∣ i) :
    toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicPlaneRep (p ^ k) i)) =
      2 • CyclicPLocalRep.one := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext r
  · simp [toCyclicPLocalRep_trivCoeff, repRingFixedDim_cyclicPlaneRep, hi]
  · simp [toCyclicPLocalRep_rotCoeff, repRingFixedDim_cyclicPlaneRep,
      (Nat.pow_dvd_pow p r.2.le).trans hi, (Nat.pow_dvd_pow p r.2).trans hi]

/-- For every nonzero $i \in \mathbb{N}$, `toCyclicPLocalRep` maps $[\lambda(i)]$ to
`CyclicPLocalRep.lamNat k (multiplicity p i)`. -/
theorem toCyclicPLocalRep_cyclicPlaneRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) {i : ℕ} (hi : i ≠ 0) :
    toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicPlaneRep (p ^ k) i)) =
      CyclicPLocalRep.lamNat k (multiplicity p i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hlt : multiplicity p i < k
  · rw [CyclicPLocalRep.lamNat_of_lt hlt]
    ext r
    · simp only [toCyclicPLocalRep_trivCoeff, repRingFixedDim_cyclicPlaneRep,
        Nat.pow_dvd_iff_le_multiplicity hp.ne_one hi, not_le.mpr hlt, ↓reduceIte,
        CyclicPLocalRep.lam_trivCoeff]
    · simp only [toCyclicPLocalRep_rotCoeff, repRingFixedDim_cyclicPlaneRep,
        Nat.pow_dvd_iff_le_multiplicity hp.ne_one hi, CyclicPLocalRep.lam_rotCoeff]
      by_cases hreq : r.1 = multiplicity p i
      · simp [(Fin.ext hreq : r = ⟨multiplicity p i, hlt⟩)]
      · have hr : r ≠ ⟨multiplicity p i, hlt⟩ := fun h ↦ hreq (congrArg Fin.val h)
        by_cases hle : r.1 ≤ multiplicity p i
        · simp [hr, hle, show r.1 + 1 ≤ multiplicity p i by omega]
        · simp [hr, hle, show ¬ (r.1 + 1 ≤ multiplicity p i) by omega]
  · rw [CyclicPLocalRep.lamNat_of_le (not_lt.mp hlt)]
    exact toCyclicPLocalRep_cyclicPlaneRep_of_dvd hp hp_odd k
      ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hi).mpr (not_lt.mp hlt))

/-- Exact $p$-local equivalence criterion for real 2D rotation representations: for nonzero $i, j$,
$[\lambda(i)]$ and $[\lambda(j)]$ have the same image in `CyclicPLocalRep k` iff
$\min(\nu_p(i), k) = \min(\nu_p(j), k)$. -/
theorem toCyclicPLocalRep_cyclicPlaneRep_eq_iff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicPlaneRep (p ^ k) i)) =
        toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicPlaneRep (p ^ k) j)) ↔
      min (multiplicity p i) k = min (multiplicity p j) k := by
  rw [toCyclicPLocalRep_cyclicPlaneRep hp hp_odd k hi,
    toCyclicPLocalRep_cyclicPlaneRep hp hp_odd k hj, CyclicPLocalRep.lamNat_eq_iff]

/-- `toCyclicPLocalRep` maps `[cyclicRegRep (p ^ k)]` to `CyclicPLocalRep.reg p k`. -/
@[simp] theorem toCyclicPLocalRep_cyclicRegRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    toCyclicPLocalRep hp hp_odd k (SplitK0.of (cyclicRegRep (p ^ k))) =
      CyclicPLocalRep.reg p k := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  ext r
  · simp [toCyclicPLocalRep_trivCoeff]
  · simp only [toCyclicPLocalRep_rotCoeff, repRingFixedDim_cyclicRegRep,
      CyclicPLocalRep.reg_rotCoeff]
    have hcast : ((p ^ (k - 1 - r.1) * (p - 1) : ℕ) : ℤ) +
        ((p ^ (k - (r.1 + 1)) : ℕ) : ℤ) = ((p ^ (k - r.1) : ℕ) : ℤ) := by
      exact_mod_cast CyclicPLocalRep.pow_sub_pred_mul_sub_one hp.one_le r.2
    rw [show ((p ^ (k - r.1) : ℕ) : ℤ) - ((p ^ (k - (r.1 + 1)) : ℕ) : ℤ) =
      ((p ^ (k - 1 - r.1) * (p - 1) : ℕ) : ℤ) by omega]
    exact_mod_cast (rfl : ((p ^ (k - 1 - r.1) * (p - 1) / 2 : ℕ) : ℤ) =
      ((p ^ (k - 1 - r.1) * (p - 1) : ℕ) : ℤ) / 2)

/-- `toCyclicPLocalRep` maps the partial sum $\sum_{i=1}^{\ell} [\lambda(i)]$ to `sumLam p k ℓ`. -/
theorem toCyclicPLocalRep_sum_Icc_cyclicPlaneRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k ℓ : ℕ) :
    toCyclicPLocalRep hp hp_odd k
        (∑ i ∈ Finset.Icc 1 ℓ, SplitK0.of (cyclicPlaneRep (p ^ k) i)) =
      CyclicPLocalRep.sumLam p k ℓ := by
  rw [map_sum, CyclicPLocalRep.sumLam]
  exact Finset.sum_congr rfl fun i hi ↦
    toCyclicPLocalRep_cyclicPlaneRep hp hp_odd k (by simp only [Finset.mem_Icc] at hi; omega)

@[simp] theorem toCyclicPLocalRep_fromCyclicPLocalRep {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (k : ℕ) (V : CyclicPLocalRep k) :
    toCyclicPLocalRep hp hp_odd k (fromCyclicPLocalRep p k V) = V := by
  rw [fromCyclicPLocalRep_def, map_add, map_zsmul, map_sum, toCyclicPLocalRep_cyclicTrivRep]
  have hterm (r : Fin k) :
      toCyclicPLocalRep hp hp_odd k
          (V.rotCoeff r • SplitK0.of (cyclicPlaneRep (p ^ k) (p ^ r.1))) =
        V.rotCoeff r • CyclicPLocalRep.lam r := by
    rw [map_zsmul, toCyclicPLocalRep_cyclicPlaneRep hp hp_odd k (pow_ne_zero r.1 hp.ne_zero)]
    have hmult : multiplicity p (p ^ r.1) = r.1 := le_antisymm
      (by by_contra hgt
          have hdvd := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
            (pow_ne_zero r.1 hp.ne_zero)).mpr (show r.1 + 1 ≤ multiplicity p (p ^ r.1) by omega)
          exact absurd (Nat.le_of_dvd (pow_pos hp.pos r.1) hdvd)
            (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r.1))))
      ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one (pow_ne_zero r.1 hp.ne_zero)).mp dvd_rfl)
    rw [hmult, CyclicPLocalRep.lamNat_of_lt r.2]
  simp_rw [hterm]
  exact (CyclicPLocalRep.eq_triv_add_sum_lam V).symm

/-- `toCyclicPLocalRep` is surjective onto `CyclicPLocalRep k`. -/
theorem toCyclicPLocalRep_surjective {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    Function.Surjective (toCyclicPLocalRep hp hp_odd k) :=
  Function.RightInverse.surjective (toCyclicPLocalRep_fromCyclicPLocalRep hp hp_odd k)

/-- `toCyclicPLocalRep` intertwines subgroup restriction on $RO(C_{p^k})$ with
`CyclicPLocalRep.res`. -/
theorem toCyclicPLocalRep_repRingRes {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {m k : ℕ} (hm : m ≤ k) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    toCyclicPLocalRep hp hp_odd m (repRingRes ℝ (cyclicSubgroupHom p hm) x) =
      CyclicPLocalRep.res m hm (toCyclicPLocalRep hp hp_odd k x) := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  ext s
  · rw [CyclicPLocalRep.res_trivCoeff, fixedDim_toCyclicPLocalRep hp hp_odd hm x]
    exact repRingFixedDim_repRingRes p (le_refl m) hm x
  · simp only [toCyclicPLocalRep_rotCoeff, CyclicPLocalRep.res_rotCoeff, repRingFixedDim_repRingRes]

namespace CyclicPLocalRep

/-- Full-period sum in `CyclicPLocalRep k`: $\sum_{i=1}^{p^k} \lambda(i) = 2 \rho_{p^k}$. -/
theorem sumLam_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    sumLam p k (p ^ k) = 2 • reg p k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← toCyclicPLocalRep_sum_Icc_cyclicPlaneRep hp hp_odd k (p ^ k),
    sum_Icc_of_cyclicPlaneRep_eq_two_smul_regRep (p ^ k), map_nsmul,
    toCyclicPLocalRep_cyclicRegRep hp hp_odd k]

/-- Periodicity of `sumLam`:
$\sum_{i=1}^{\ell + p^k} \lambda(i) = \sum_{i=1}^{\ell} \lambda(i) + 2 \rho_{p^k}$. -/
theorem sumLam_add_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k ℓ : ℕ) :
    sumLam p k (ℓ + p ^ k) = sumLam p k ℓ + 2 • reg p k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← toCyclicPLocalRep_sum_Icc_cyclicPlaneRep hp hp_odd k (ℓ + p ^ k),
    ← toCyclicPLocalRep_sum_Icc_cyclicPlaneRep hp hp_odd k ℓ, ← sumLam_pow hp hp_odd k,
    ← toCyclicPLocalRep_sum_Icc_cyclicPlaneRep hp hp_odd k (p ^ k), ← map_add]
  congr 1
  have hshift : ∑ i ∈ Finset.Icc (p ^ k + 1) (p ^ k + ℓ), SplitK0.of (cyclicPlaneRep (p ^ k) i) =
      ∑ i ∈ Finset.Icc 1 ℓ, SplitK0.of (cyclicPlaneRep (p ^ k) i) :=
    Finset.sum_bij (fun i _ ↦ i - p ^ k)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨j + p ^ k, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        conv_lhs => rw [show i = i - p ^ k + p ^ k by omega]
        exact of_cyclicPlaneRep_add_period (p ^ k) (i - p ^ k)
  rw [show Finset.Icc 1 (ℓ + p ^ k) =
        Finset.Icc 1 (p ^ k) ∪ Finset.Icc (p ^ k + 1) (p ^ k + ℓ) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega), hshift, add_comm]

/-- Half-period sum in `CyclicPLocalRep k`:
$\sum_{i=1}^{(p^k - 1)/2} \lambda(i) = \overline{\rho}_{p^k}$. -/
theorem sumLam_half_pred {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    sumLam p k ((p ^ k - 1) / 2) = redReg p k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hreg := congrArg (toCyclicPLocalRep hp hp_odd k) (of_cyclicRegRep_prime_pow hp hp_odd k)
  rw [toCyclicPLocalRep_cyclicRegRep hp hp_odd k, map_add, toCyclicPLocalRep_cyclicTrivRep,
    toCyclicPLocalRep_sum_Icc_cyclicPlaneRep] at hreg
  rw [redReg_def, hreg, add_sub_cancel_left]

/-- Punctured full-period sum: $\sum_{i=1}^{p^k - 1} \lambda(i) = 2 \overline{\rho}_{p^k}$. -/
theorem sumLam_pow_sub_one {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    sumLam p k (p ^ k - 1) = 2 • redReg p k := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hsucc : sumLam p k (p ^ k) =
      sumLam p k (p ^ k - 1) + lamNat k (multiplicity p (p ^ k)) := by
    simpa [Nat.sub_add_cancel hpk] using sumLam_succ p k (p ^ k - 1)
  have hge : k ≤ multiplicity p (p ^ k) :=
    (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (pow_ne_zero k hp.ne_zero)).mp dvd_rfl
  rw [sumLam_pow hp hp_odd k, lamNat_of_le hge] at hsucc
  rw [redReg_def, smul_sub]
  exact eq_sub_of_add_eq hsucc.symm

/-- Every partial sum below $p^k$ is bounded above by $2 \overline{\rho}_{p^k}$. -/
theorem sumLam_le_two_smul_redReg {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) {k ℓ : ℕ}
    (hℓ : ℓ < p ^ k) :
    sumLam p k ℓ ≤ 2 • redReg p k := by
  rw [← sumLam_pow_sub_one hp hp_odd k]
  exact sumLam_mono p k (Nat.le_pred_of_lt hℓ)

/-- Multi-period shift for `sumLam`: adding `q * p ^ k` adds `q • (2 • reg p k)`. -/
theorem sumLam_add_mul_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k q r : ℕ) :
    sumLam p k (r + q * p ^ k) = sumLam p k r + q • (2 • reg p k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_one_mul, ← add_assoc, sumLam_add_pow hp hp_odd k, ih, add_nsmul, one_nsmul]; abel

/-- For `m < p`, all indices `1 ≤ i ≤ m` are coprime to `p`, so `sumLam p k m = m • lamNat k 0`. -/
theorem sumLam_lt_p {p k m : ℕ} (hm : m < p) : sumLam p k m = m • lamNat k 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sumLam_succ, ih (by omega),
      multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm),
      add_nsmul, one_nsmul]

/-- A $p$-local virtual representation $U \in \mathrm{CyclicPLocalRep}\ h$ is *supported below
level `j`* (`IsSupportedBelow j U`) if it is a nonnegative sum of $\lambda_r$ with $r \le j$. -/
def IsSupportedBelow {h : ℕ} (j : ℕ) (U : CyclicPLocalRep h) : Prop :=
  U.trivCoeff = 0 ∧ (∀ r : Fin h, 0 ≤ U.rotCoeff r) ∧ (∀ r : Fin h, j < r.1 → U.rotCoeff r = 0)

@[simp, grind =] theorem isSupportedBelow_iff {h : ℕ} (j : ℕ) (U : CyclicPLocalRep h) :
    U.IsSupportedBelow j ↔ U.trivCoeff = 0 ∧ (∀ r : Fin h, 0 ≤ U.rotCoeff r) ∧
      (∀ r : Fin h, j < r.1 → U.rotCoeff r = 0) := Iff.rfl

/-- The zero virtual representation is supported below any level `j`. -/
theorem isSupportedBelow_zero {h : ℕ} (j : ℕ) :
    (0 : CyclicPLocalRep h).IsSupportedBelow j := ⟨rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- Any rotation generator `lam r` with `r.1 ≤ j` is supported below `j`. -/
theorem isSupportedBelow_lam {h j : ℕ} {r : Fin h} (hr : r.1 ≤ j) :
    (lam r).IsSupportedBelow j :=
  ⟨rfl, fun s ↦ by simp only [lam_rotCoeff]; split_ifs <;> omega, fun s hs ↦ by
    simp only [lam_rotCoeff, ite_eq_right_iff]; intro heq; subst heq; omega⟩

/-- `lamNat h s` with `s ≤ j` and `s < h` is supported below `j`. -/
theorem isSupportedBelow_lamNat {h j s : ℕ} (hsj : s ≤ j) (hsh : s < h) :
    (lamNat h s).IsSupportedBelow j :=
  lamNat_of_lt hsh ▸ isSupportedBelow_lam hsj

/-- The reduced regular representation `redReg p h` is supported below `j` when `h ≤ j + 1`. -/
theorem isSupportedBelow_redReg {p h j : ℕ} (hj : h ≤ j + 1) :
    (redReg p h).IsSupportedBelow j :=
  ⟨redReg_trivCoeff p h, fun _ ↦ Int.natCast_nonneg _, fun r hr ↦ by omega⟩

/-- Sums of representations supported below `j` remain supported below `j`. -/
theorem IsSupportedBelow.add {h j : ℕ} {U W : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j) (hW : W.IsSupportedBelow j) : (U + W).IsSupportedBelow j :=
  ⟨by rw [add_trivCoeff, hU.1, hW.1, add_zero], fun r ↦ add_nonneg (hU.2.1 r) (hW.2.1 r),
    fun r hr ↦ by rw [add_rotCoeff, hU.2.2 r hr, hW.2.2 r hr, add_zero]⟩

/-- Natural-number scalar multiples preserve `IsSupportedBelow`. -/
theorem IsSupportedBelow.nsmul {h j : ℕ} {U : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j) (c : ℕ) : (c • U).IsSupportedBelow j :=
  ⟨by simp [hU.1], fun r ↦ mul_nonneg (Int.natCast_nonneg c) (hU.2.1 r),
    fun r hr ↦ by simp [hU.2.2 r hr]⟩

/-- Nonnegative integer scalar multiples preserve `IsSupportedBelow`. -/
theorem IsSupportedBelow.zsmul_of_nonneg {h j : ℕ} {U : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j) {c : ℤ} (hc : 0 ≤ c) : (c • U).IsSupportedBelow j :=
  ⟨by simp [hU.1], fun r ↦ mul_nonneg hc (hU.2.1 r), fun r hr ↦ by simp [hU.2.2 r hr]⟩

/-- Monotonicity of `IsSupportedBelow` in the support threshold. -/
theorem IsSupportedBelow.mono {h j₁ j₂ : ℕ} {U : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j₁) (hj : j₁ ≤ j₂) : U.IsSupportedBelow j₂ :=
  ⟨hU.1, hU.2.1, fun r hr ↦ hU.2.2 r (lt_of_le_of_lt hj hr)⟩

/-- Total rotation-multiplicity weight `∑ r, (U.rotCoeff r).toNat` for `IsSupportedBelow`. -/
def rotWeight {h : ℕ} (U : CyclicPLocalRep h) : ℕ := ∑ r : Fin h, (U.rotCoeff r).toNat

/-- Definitional formula for `rotWeight U`. -/
theorem rotWeight_def {h : ℕ} (U : CyclicPLocalRep h) :
    U.rotWeight = ∑ r : Fin h, (U.rotCoeff r).toNat := rfl

/-- If `U` is supported below `j` and has zero rotation weight, then `U = 0`. -/
lemma eq_zero_of_rotWeight_zero {h j : ℕ} {U : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j) (hw : U.rotWeight = 0) : U = 0 := by
  ext r; · exact hU.1
  · have h0 : (U.rotCoeff r).toNat = 0 := (Finset.sum_eq_zero_iff.mp hw) r (Finset.mem_univ r)
    have hnn := hU.2.1 r; rw [zero_rotCoeff]; omega

/-- Peeling step for `IsSupportedBelow`: if `0 < U.rotWeight`, there is `r ≤ j` such that
`U - lam r` remains supported below `j` with strictly smaller `rotWeight`. -/
lemma exists_peel_lam {h j : ℕ} {U : CyclicPLocalRep h}
    (hU : U.IsSupportedBelow j) (hw : 0 < U.rotWeight) :
    ∃ r : Fin h, r.1 ≤ j ∧ (U - lam r).IsSupportedBelow j ∧
      (U - lam r).rotWeight < U.rotWeight := by
  have hex : ∃ r : Fin h, 0 < (U.rotCoeff r).toNat := by
    by_contra hall; push Not at hall
    have h0 : U.rotWeight = 0 := Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hall r)
    omega
  obtain ⟨r, hr⟩ := hex
  have hr_pos : 0 < U.rotCoeff r := by omega
  have hr_le : r.1 ≤ j := by by_contra hgt; have := hU.2.2 r (not_le.mp hgt); omega
  refine ⟨r, hr_le, ⟨by simp [hU.1], fun s ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
  · simp only [sub_rotCoeff, lam_rotCoeff]; have hnn := hU.2.1 s
    split_ifs with heq; · subst heq; omega
    · omega
  · simp only [sub_rotCoeff, lam_rotCoeff, hU.2.2 s hs]
    have hne : s ≠ r := fun heq ↦ by subst heq; omega
    simp [hne]
  · rw [rotWeight_def, rotWeight_def]
    refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
    · simp only [sub_rotCoeff, lam_rotCoeff]; have hnn := hU.2.1 s; split_ifs <;> omega
    · simp only [sub_rotCoeff, lam_rotCoeff, ite_true]; omega

end CyclicPLocalRep

end Bridge

/-! ### 3. Concrete `[Nontrivial]` Witnesses at $C_9$ ($p = 3, k = 2$) -/

section Witnesses

/-- Concrete regular-representation decomposition for $C_9$:
$\rho_9 = 1 + \lambda_1 + 3 \lambda_0$. -/
theorem reg_three_two_eq :
    CyclicPLocalRep.reg 3 2 =
      CyclicPLocalRep.one + CyclicPLocalRep.lam ⟨1, by omega⟩ +
        3 • CyclicPLocalRep.lam ⟨0, by omega⟩ := by
  ext r
  · decide
  · fin_cases r <;> decide

/-- Total dimension of $\rho_9$ is $9$. -/
theorem dim_reg_three_two : CyclicPLocalRep.dim 2 (CyclicPLocalRep.reg 3 2) = 9 := by
  simpa using CyclicPLocalRep.dim_reg (k := 2) (p := 3) (by decide : Odd 3)

/-- Fixed-point dimensions of $\rho_9$ at $e$, $C_3$, and $C_9$ are $9$, $3$, and $1$. -/
theorem fixedDim_reg_three_two :
    CyclicPLocalRep.fixedDim 2 0 (CyclicPLocalRep.reg 3 2) = 9 ∧
      CyclicPLocalRep.fixedDim 2 1 (CyclicPLocalRep.reg 3 2) = 3 ∧
      CyclicPLocalRep.fixedDim 2 2 (CyclicPLocalRep.reg 3 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using CyclicPLocalRep.fixedDim_reg (p := 3) (k := 2) (m := 0) (by decide) (by omega)
  · simpa using CyclicPLocalRep.fixedDim_reg (p := 3) (k := 2) (m := 1) (by decide) (by omega)
  · simp

/-- Concrete `[Nontrivial]` witness on $C_9$ exhibiting effective/non-effective virtual
representations and $p$-local identification of $[\lambda(1)]$ with $[\lambda(2)]$ versus
$[\lambda(3)]$. -/
theorem exists_nontrivial_cyclicPLocalRep_witness :
    Nontrivial (CyclicPLocalRep 2) ∧
      (CyclicPLocalRep.reg 3 2).IsEffective ∧
      ¬ (-(CyclicPLocalRep.one : CyclicPLocalRep 2)).IsEffective ∧
      toCyclicPLocalRep (by decide : Nat.Prime 3) (by decide) 2
          (SplitK0.of (cyclicPlaneRep (3 ^ 2) 1)) =
        toCyclicPLocalRep (by decide : Nat.Prime 3) (by decide) 2
          (SplitK0.of (cyclicPlaneRep (3 ^ 2) 2)) ∧
      toCyclicPLocalRep (by decide : Nat.Prime 3) (by decide) 2
          (SplitK0.of (cyclicPlaneRep (3 ^ 2) 1)) ≠
        toCyclicPLocalRep (by decide : Nat.Prime 3) (by decide) 2
          (SplitK0.of (cyclicPlaneRep (3 ^ 2) 3)) := by
  have hp : Nat.Prime 3 := by decide
  have hodd : (3 : ℕ) ≠ 2 := by decide
  have hm1 : multiplicity 3 1 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  have hm2 : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  have hm3 : multiplicity 3 3 = 1 := Nat.multiplicity_self (by decide)
  refine ⟨inferInstance, CyclicPLocalRep.isEffective_reg 3 2, ?_, ?_, ?_⟩
  · intro h; have h1 := h.1; simp at h1
  · rw [toCyclicPLocalRep_cyclicPlaneRep_eq_iff hp hodd 2 (by decide) (by decide), hm1, hm2]
  · rw [ne_eq, toCyclicPLocalRep_cyclicPlaneRep_eq_iff hp hodd 2 (by decide) (by decide), hm1, hm3]
    decide

end Witnesses

end AlgebraicTopology
