module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Iwasawa Coweight Cones, Borel Modulus Cancellation, and Spherical Whittaker Functions

This module establishes the combinatorial and algebraic core of unramified Whittaker models on
$\mathrm{GL}_m(F_v)$ underlying local Whittaker--Plancherel unfolding on
$\mathrm{U}(n)(F_v) \times \mathrm{U}(n + 1)(F_v) \simeq
\mathrm{GL}_n(F_v) \times \mathrm{GL}_{n + 1}(F_v)$.

## Main declarations

* `IsDominantCoweight`, `dominantCoweightCone`, `IsNonnegDominantCoweight`,
  `nonnegDominantCone`, `coweightDegree`, `centralShift`, `mirabolicExtend`:
  dominant Iwasawa coweights $\Lambda_m^+$, nonnegative dominant subcones $\Lambda_{m, \ge 0}^+$,
  total degree $|\lambda|$, central coweight shifts, and mirabolic extension $\mu \mapsto (\mu, 0)$.
* `isDominantCoweight_mirabolicExtend_iff`, `nonnegDominantEquivMirabolicProdNat`,
  `nonnegDominantOneEquivNat`:
  mirabolic dominance characterization and the central-shift cone bijection
  $\Lambda_{n + 1, \ge 0}^+ \simeq \Lambda_{n, \ge 0}^+ \times \mathbb{N}$.
* `borelModulusExp`, `borelModulus`, `borelModulusHalf`, `iwasawaTorusWeight`,
  `borelModulus_rankinSelberg_eq`, `borelModulus_mirabolic_eq`:
  Borel modulus character $\delta_{B_m}(\varpi^\lambda)$, half-modulus
  $\delta_{B_m}^{1/2}(\varpi^\lambda)$, Iwasawa torus Haar weight
  $\delta_{B_m}^{-1}(\varpi^\lambda)$, and exact all-rank Borel-modulus cancellations for
  Rankin--Selberg and mirabolic integrals.
* `satakeDual`, `shintaniWhittaker`, `coweightSchurLift`, `schurRankOne`, `homogSymTwo`,
  `schurRankTwo`, `schurRankThree`:
  Shintani--Casselman--Shalika spherical Whittaker functions $W^\circ(\lambda)$, support
  vanishing off $\Lambda_m^+$, normalization $W^\circ(0) = 1$, central-shift equivariance,
  partition-to-coweight character lifts, and explicit Schur specializations in ranks $m = 1, 2, 3$.

## References

* T. Shintani, *J. Math. Soc. Japan* **28** (1976), 396--414.
* W. Casselman and J. Shalika, *Compositio Math.* **41** (1980), 207--231.
-/

@[expose] public section

open Finset

namespace UnitaryShimura.MacdonaldBesselIntegral.WhittakerUnfold

/-! ### Dominant Iwasawa coweights, mirabolic extension, and central-shift decomposition -/

section DominantCoweights

/-- A torus coweight `lam : Fin m → ℤ` of $\mathrm{GL}_m(F_v)$ is dominant when
$\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{m - 1}$. -/
def IsDominantCoweight {m : ℕ} (lam : Fin m → ℤ) : Prop :=
  Antitone lam

/-- The dominant Iwasawa coweight cone $\Lambda_m^+ \subset \mathbb{Z}^m$. -/
def dominantCoweightCone (m : ℕ) : Set (Fin m → ℤ) :=
  {lam | IsDominantCoweight lam}

/-- Membership characterization for `dominantCoweightCone`. -/
@[scoped simp] theorem mem_dominantCoweightCone_iff {m : ℕ} {lam : Fin m → ℤ} :
    lam ∈ dominantCoweightCone m ↔ IsDominantCoweight lam :=
  Iff.rfl

/-- A torus coweight `lam : Fin m → ℤ` is nonnegative dominant when it is dominant and every
entry is nonnegative ($\Lambda_{m, \ge 0}^+$). -/
def IsNonnegDominantCoweight {m : ℕ} (lam : Fin m → ℤ) : Prop :=
  IsDominantCoweight lam ∧ ∀ i : Fin m, 0 ≤ lam i

/-- The cone $\Lambda_{m, \ge 0}^+$ of nonnegative dominant coweights in $\mathbb{Z}^m$. -/
def nonnegDominantCone (m : ℕ) : Set (Fin m → ℤ) :=
  {lam | IsNonnegDominantCoweight lam}

/-- Membership characterization for `nonnegDominantCone`. -/
@[scoped simp] theorem mem_nonnegDominantCone_iff {m : ℕ} {lam : Fin m → ℤ} :
    lam ∈ nonnegDominantCone m ↔ IsNonnegDominantCoweight lam :=
  Iff.rfl

/-- The zero coweight in $\mathbb{Z}^m$ is dominant for every rank $m$. -/
theorem isDominantCoweight_zero (m : ℕ) : IsDominantCoweight (0 : Fin m → ℤ) :=
  fun _ _ _ ↦ le_rfl

/-- The zero coweight is nonnegative dominant for every rank $m$. -/
theorem isNonnegDominantCoweight_zero (m : ℕ) : IsNonnegDominantCoweight (0 : Fin m → ℤ) :=
  ⟨isDominantCoweight_zero m, fun _ ↦ le_rfl⟩

/-- Every rank-$1$ coweight `lam : Fin 1 → ℤ` is dominant ($\Lambda_1^+ = \mathbb{Z}$). -/
@[simp] theorem isDominantCoweight_fin_one (lam : Fin 1 → ℤ) : IsDominantCoweight lam :=
  fun i j _ ↦ by rw [Subsingleton.elim j i]

/-- Dominance criterion for explicit rank-$2$ coweights `![a, b]`. -/
@[simp] theorem isDominantCoweight_fin_two_iff (a b : ℤ) :
    IsDominantCoweight (![a, b] : Fin 2 → ℤ) ↔ b ≤ a := by
  refine ⟨fun h ↦ h (by decide : (0 : Fin 2) ≤ 1), fun hba i j hij ↦ ?_⟩
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hba
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Dominance criterion for explicit rank-$3$ coweights `![a, b, c]`. -/
@[simp] theorem isDominantCoweight_fin_three_iff (a b c : ℤ) :
    IsDominantCoweight (![a, b, c] : Fin 3 → ℤ) ↔ b ≤ a ∧ c ≤ b := by
  refine ⟨fun h ↦ ⟨h (by decide : (0 : Fin 3) ≤ 1), h (by decide : (1 : Fin 3) ≤ 2)⟩, ?_⟩
  rintro ⟨hba, hcb⟩ i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hba
    · exact le_trans hcb hba
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hcb
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Concrete rank-$2$ and rank-$3$ witnesses for `dominantCoweightCone` and
`nonnegDominantCone`. -/
theorem dominantCone_concrete_examples :
    (0 : Fin 2 → ℤ) ∈ nonnegDominantCone 2 ∧
      ![3, 1] ∈ nonnegDominantCone 2 ∧
      ![3, -2] ∈ dominantCoweightCone 2 ∧
      ![4, 2, -1] ∈ dominantCoweightCone 3 ∧
      ![1, 3] ∉ dominantCoweightCone 2 := by
  refine ⟨isNonnegDominantCoweight_zero 2, ⟨by simp, fun i ↦ ?_⟩, by simp, by simp, by simp⟩
  fin_cases i
  · decide
  · decide

/-- Total degree $|\lambda| = \sum_{i = 0}^{m - 1} \lambda_i$ of a coweight `lam : Fin m → ℤ`. -/
def coweightDegree {m : ℕ} (lam : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, lam i

/-- Definitional expansion of `coweightDegree`. -/
theorem coweightDegree_def {m : ℕ} (lam : Fin m → ℤ) :
    coweightDegree lam = ∑ i : Fin m, lam i :=
  rfl

/-- Degree of the zero coweight vanishes. -/
@[simp] theorem coweightDegree_zero (m : ℕ) : coweightDegree (0 : Fin m → ℤ) = 0 := by
  simp [coweightDegree]

/-- Additivity of `coweightDegree` on $\mathbb{Z}^m$. -/
theorem coweightDegree_add {m : ℕ} (lam mu : Fin m → ℤ) :
    coweightDegree (lam + mu) = coweightDegree lam + coweightDegree mu := by
  simp [coweightDegree, sum_add_distrib]

/-- Every nonnegative dominant coweight has nonnegative total degree $|\lambda| \ge 0$. -/
theorem coweightDegree_nonneg {m : ℕ} {lam : Fin m → ℤ} (h : IsNonnegDominantCoweight lam) :
    0 ≤ coweightDegree lam :=
  sum_nonneg fun i _ ↦ h.2 i

/-- Concrete degree evaluations at ranks $2$ and $3$. -/
theorem coweightDegree_concrete_examples :
    coweightDegree (![3, 1] : Fin 2 → ℤ) = 4 ∧ coweightDegree (![4, 2, -1] : Fin 3 → ℤ) = 5 :=
  ⟨by simp [coweightDegree, Fin.sum_univ_two], by simp [coweightDegree, Fin.sum_univ_three]⟩

/-- Central coweight shift $\lambda + c \mathbf{1}_m$ corresponding to $\varpi^c I_m$. -/
def centralShift {m : ℕ} (c : ℤ) (lam : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ lam i + c

/-- Coordinate evaluation of `centralShift`. -/
@[simp] theorem centralShift_apply {m : ℕ} (c : ℤ) (lam : Fin m → ℤ) (i : Fin m) :
    centralShift c lam i = lam i + c :=
  rfl

/-- Shifting by `0` is the identity on coweights. -/
@[simp] theorem centralShift_zero {m : ℕ} (lam : Fin m → ℤ) : centralShift 0 lam = lam := by
  ext i
  simp [centralShift]

/-- Composition law for central coweight shifts. -/
theorem centralShift_centralShift {m : ℕ} (c d : ℤ) (lam : Fin m → ℤ) :
    centralShift c (centralShift d lam) = centralShift (d + c) lam := by
  ext i
  simp [centralShift, add_assoc]

/-- Dominance is invariant under arbitrary integer central shifts. -/
@[simp] theorem isDominantCoweight_centralShift_iff {m : ℕ} (c : ℤ) (lam : Fin m → ℤ) :
    IsDominantCoweight (centralShift c lam) ↔ IsDominantCoweight lam := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hstep : centralShift c lam j ≤ centralShift c lam i := h hij
    simp only [centralShift_apply] at hstep
    omega
  · have hstep : lam j ≤ lam i := h hij
    simp only [centralShift_apply]
    omega

/-- Total degree shifts by $m c$ under `centralShift c`. -/
theorem coweightDegree_centralShift {m : ℕ} (c : ℤ) (lam : Fin m → ℤ) :
    coweightDegree (centralShift c lam) = coweightDegree lam + (m : ℤ) * c := by
  simp [coweightDegree, centralShift, sum_add_distrib]

/-- Concrete central-shift evaluations in ranks $2$ and $3$. -/
theorem centralShift_concrete_examples :
    centralShift 2 (![3, 0] : Fin 2 → ℤ) = ![5, 2] ∧
      centralShift (-1) (![4, 2, 1] : Fin 3 → ℤ) = ![3, 1, 0] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · decide
    · decide
  · ext i
    fin_cases i
    · decide
    · decide
    · decide

/-- Mirabolic coweight extension $\mu \mapsto (\mu, 0) \in \mathbb{Z}^{n + 1}$. -/
def mirabolicExtend {n : ℕ} (mu : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc mu 0

/-- Definitional expansion of `mirabolicExtend`. -/
theorem mirabolicExtend_def {n : ℕ} (mu : Fin n → ℤ) :
    mirabolicExtend mu = Fin.snoc mu 0 :=
  rfl

/-- Evaluation of `mirabolicExtend` on `i.castSucc`. -/
@[simp] theorem mirabolicExtend_castSucc {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) :
    mirabolicExtend mu i.castSucc = mu i := by
  simp [mirabolicExtend]

/-- Evaluation of `mirabolicExtend` at `Fin.last n`. -/
@[simp] theorem mirabolicExtend_last {n : ℕ} (mu : Fin n → ℤ) :
    mirabolicExtend mu (Fin.last n) = 0 := by
  simp [mirabolicExtend]

/-- Mirabolic extension of the zero coweight is the zero coweight. -/
@[simp] theorem mirabolicExtend_zero (n : ℕ) : mirabolicExtend (0 : Fin n → ℤ) = 0 := by
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp
  · simp

/-- Mirabolic extension preserves total coweight degree: $|(\mu, 0)| = |\mu|$. -/
@[simp] theorem coweightDegree_mirabolicExtend {n : ℕ} (mu : Fin n → ℤ) :
    coweightDegree (mirabolicExtend mu) = coweightDegree mu := by
  simp [coweightDegree, Fin.sum_univ_castSucc]

/-- **Mirabolic dominance equivalence**: $(\mu, 0) \in \Lambda_{n + 1}^+$ if and only if
$\mu \in \Lambda_{n, \ge 0}^+$. -/
@[simp] theorem isDominantCoweight_mirabolicExtend_iff {n : ℕ} {mu : Fin n → ℤ} :
    IsDominantCoweight (mirabolicExtend mu) ↔ IsNonnegDominantCoweight mu := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa using (h (Fin.castSucc_le_castSucc_iff.mpr hij) :
        mirabolicExtend mu j.castSucc ≤ mirabolicExtend mu i.castSucc)
    · simpa using (h (Fin.le_last i.castSucc) :
        mirabolicExtend mu (Fin.last n) ≤ mirabolicExtend mu i.castSucc)
  · rintro ⟨hanti, hnonneg⟩ a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simpa using hanti (Fin.castSucc_le_castSucc_iff.mp hab)
      · simpa using hnonneg i
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · exact absurd (lt_of_le_of_lt hab (Fin.castSucc_lt_last j)) (lt_irrefl _)
      · simp

/-- Concrete mirabolic extension evaluations at ranks $1 \to 2$ and $2 \to 3$. -/
theorem mirabolicExtend_concrete_examples :
    mirabolicExtend (![3] : Fin 1 → ℤ) = ![3, 0] ∧
      mirabolicExtend (![4, 1] : Fin 2 → ℤ) = ![4, 1, 0] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · rfl
    · rfl
  · ext i
    fin_cases i
    · rfl
    · rfl
    · rfl

/-- Canonical bijection $\Lambda_{n + 1, \ge 0}^+ \simeq \Lambda_{n, \ge 0}^+ \times \mathbb{N}$
decomposing $\lambda$ into $\mu_i = \lambda_i - \lambda_n$ and $r = \lambda_n \in \mathbb{N}$. -/
def nonnegDominantEquivMirabolicProdNat (n : ℕ) :
    nonnegDominantCone (n + 1) ≃ nonnegDominantCone n × ℕ where
  toFun lam :=
    (⟨fun i ↦ lam.1 i.castSucc - lam.1 (Fin.last n), by
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · have hstep : lam.1 j.castSucc ≤ lam.1 i.castSucc :=
            lam.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij)
          dsimp only
          omega
        · have hstep : lam.1 (Fin.last n) ≤ lam.1 i.castSucc :=
            lam.2.1 (Fin.le_last i.castSucc)
          dsimp only
          omega⟩,
      (lam.1 (Fin.last n)).toNat)
  invFun p :=
    ⟨centralShift (p.2 : ℤ) (mirabolicExtend p.1.1), by
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [isDominantCoweight_centralShift_iff, isDominantCoweight_mirabolicExtend_iff]
        exact p.1.2
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hj := p.1.2.2 j
          simp only [centralShift_apply, mirabolicExtend_castSucc]
          omega
        · simp⟩
  left_inv lam := by
    apply Subtype.ext
    ext i
    have htoNat : ((lam.1 (Fin.last n)).toNat : ℤ) = lam.1 (Fin.last n) :=
      Int.toNat_of_nonneg (lam.2.2 (Fin.last n))
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [htoNat]
    · simp [htoNat]
  right_inv p := by
    rcases p with ⟨mu, r⟩
    ext i
    · simp
    · simp

/-- Underlying coweight formula for `(nonnegDominantEquivMirabolicProdNat n).symm`. -/
@[scoped simp] theorem coe_nonnegDominantEquivMirabolicProdNat_symm (n : ℕ)
    (mu : nonnegDominantCone n) (r : ℕ) :
    ((nonnegDominantEquivMirabolicProdNat n).symm (mu, r) : Fin (n + 1) → ℤ) =
      centralShift (r : ℤ) (mirabolicExtend mu.1) :=
  rfl

/-- Degree decomposition along `(nonnegDominantEquivMirabolicProdNat n).symm`. -/
theorem coweightDegree_nonnegDominantEquivMirabolicProdNat_symm (n : ℕ)
    (mu : nonnegDominantCone n) (r : ℕ) :
    coweightDegree ((nonnegDominantEquivMirabolicProdNat n).symm (mu, r)).1 =
      coweightDegree mu.1 + ((n + 1 : ℕ) : ℤ) * (r : ℤ) := by
  rw [coe_nonnegDominantEquivMirabolicProdNat_symm, coweightDegree_centralShift,
    coweightDegree_mirabolicExtend]

/-- Concrete evaluations of `nonnegDominantEquivMirabolicProdNat` at $n = 1$. -/
theorem nonnegDominantEquivMirabolicProdNat_concrete :
    (nonnegDominantEquivMirabolicProdNat 1 ⟨![5, 2], ⟨by simp, fun i ↦ by
      fin_cases i
      · decide
      · decide⟩⟩).2 = 2 ∧
      (nonnegDominantEquivMirabolicProdNat 1 ⟨0, isNonnegDominantCoweight_zero 2⟩).2 = 0 :=
  ⟨rfl, rfl⟩

/-- Canonical equivalence $\Lambda_{1, \ge 0}^+ \simeq \mathbb{N}$ sending
$\lambda \mapsto \lambda_0$. -/
def nonnegDominantOneEquivNat : nonnegDominantCone 1 ≃ ℕ where
  toFun lam := (lam.1 0).toNat
  invFun k := ⟨![(k : ℤ)], ⟨isDominantCoweight_fin_one _, fun i ↦ by
    fin_cases i
    exact Nat.cast_nonneg k⟩⟩
  left_inv lam := by
    apply Subtype.ext
    ext i
    fin_cases i
    exact Int.toNat_of_nonneg (lam.2.2 0)
  right_inv k := Int.toNat_natCast k

/-- Concrete evaluations of `nonnegDominantOneEquivNat`. -/
theorem nonnegDominantOneEquivNat_concrete :
    nonnegDominantOneEquivNat ⟨![4], ⟨isDominantCoweight_fin_one _, fun i ↦ by
      fin_cases i
      decide⟩⟩ = 4 ∧
      nonnegDominantOneEquivNat ⟨0, isNonnegDominantCoweight_zero 1⟩ = 0 :=
  ⟨rfl, rfl⟩

end DominantCoweights

/-! ### Borel modulus $\delta_{B_m}$, half-modulus $\delta_{B_m}^{1/2}$, and cancellation -/

section BorelModulus

/-- Integer root-pairing exponent $E_m(\lambda) = \sum_{i = 0}^{m - 1} (m - 1 - 2i) \lambda_i$ of
the Borel modulus on $\mathrm{GL}_m(F_v)$. -/
def borelModulusExp {m : ℕ} (lam : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- The Borel modulus exponent of the zero coweight vanishes. -/
@[simp] theorem borelModulusExp_zero (m : ℕ) : borelModulusExp (0 : Fin m → ℤ) = 0 := by
  simp [borelModulusExp]

/-- Additivity of `borelModulusExp` on $\mathbb{Z}^m$. -/
theorem borelModulusExp_add {m : ℕ} (lam mu : Fin m → ℤ) :
    borelModulusExp (lam + mu) = borelModulusExp lam + borelModulusExp mu := by
  simp [borelModulusExp, mul_add, sum_add_distrib]

/-- The sum of Borel root weights $\sum_{i = 0}^{m - 1} (m - 1 - 2i)$ vanishes for all $m \ge 0$. -/
theorem sum_borelRootWeights_eq_zero (m : ℕ) :
    (∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ))) = 0 := by
  set S : ℤ := ∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ))
  have hrev : S = -S := by
    calc
      S = ∑ i : Fin m, ((m : ℤ) - 1 - 2 * ((i.rev : ℕ) : ℤ)) :=
        (Equiv.sum_comp Fin.revPerm fun j : Fin m ↦ ((m : ℤ) - 1 - 2 * (j : ℤ))).symm
      _ = ∑ i : Fin m, -((m : ℤ) - 1 - 2 * (i : ℤ)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        have hlt : (i : ℕ) < m := i.isLt
        rw [Fin.val_rev]
        omega
      _ = -S := by simp [S]
  omega

/-- Central-shift invariance of `borelModulusExp`: $E_m(\lambda + c\mathbf{1}) = E_m(\lambda)$. -/
@[simp] theorem borelModulusExp_centralShift {m : ℕ} (c : ℤ) (lam : Fin m → ℤ) :
    borelModulusExp (centralShift c lam) = borelModulusExp lam := by
  calc
    borelModulusExp (centralShift c lam)
        = (∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ)) * lam i) +
            (∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ))) * c := by
          simp only [borelModulusExp, centralShift_apply, mul_add, sum_add_distrib, sum_mul]
    _ = borelModulusExp lam := by
          rw [sum_borelRootWeights_eq_zero, zero_mul, add_zero]
          rfl

/-- **All-rank mirabolic Borel-exponent shift**:
$E_{n + 1}(\lambda, 0) = E_n(\lambda) + |\lambda|$. -/
theorem borelModulusExp_mirabolicExtend {n : ℕ} (lam : Fin n → ℤ) :
    borelModulusExp (mirabolicExtend lam) = borelModulusExp lam + coweightDegree lam := by
  unfold borelModulusExp coweightDegree
  rw [Fin.sum_univ_castSucc, mirabolicExtend_last, mul_zero, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mirabolicExtend_castSucc, Fin.val_castSucc]
  push_cast
  ring

/-- **All-rank Rankin--Selberg Borel-exponent identity** over $\mathbb{Q}$:
$\frac{1}{2}\sum_{i = 0}^{n - 1} (n - 2i) \lambda_i +
 \frac{1}{2}\sum_{i = 0}^{n - 1} (n - 1 - 2i) \lambda_i -
 \sum_{i = 0}^{n - 1} (n - 1 - 2i) \lambda_i = \frac{1}{2} |\lambda|$. -/
theorem borelModulusExp_rankinSelberg_half {n : ℕ} (lam : Fin n → ℤ) :
    (1 / 2 : ℚ) * (∑ i : Fin n, ((n : ℚ) - 2 * (i : ℚ)) * (lam i : ℚ)) +
      (1 / 2 : ℚ) * (borelModulusExp lam : ℚ) - (borelModulusExp lam : ℚ) =
        (1 / 2 : ℚ) * (coweightDegree lam : ℚ) := by
  have hmir : (∑ i : Fin n, ((n : ℚ) - 2 * (i : ℚ)) * (lam i : ℚ)) =
      (borelModulusExp (mirabolicExtend lam) : ℚ) := by
    unfold borelModulusExp
    rw [Fin.sum_univ_castSucc, mirabolicExtend_last, mul_zero, add_zero]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mirabolicExtend_castSucc, Fin.val_castSucc]
    ring
  rw [hmir, borelModulusExp_mirabolicExtend]
  push_cast
  ring

/-- Concrete evaluations of `borelModulusExp` at ranks $2$ and $3$. -/
theorem borelModulusExp_concrete_examples :
    borelModulusExp (![3, 1] : Fin 2 → ℤ) = 2 ∧ borelModulusExp (![4, 2, -1] : Fin 3 → ℤ) = 10 :=
  ⟨by simp [borelModulusExp, Fin.sum_univ_two], by simp [borelModulusExp, Fin.sum_univ_three]⟩

/-- The Borel modulus character $\delta_{B_m}(\varpi^\lambda) = q^{-E_m(\lambda)}$. -/
noncomputable def borelModulus {m : ℕ} (q : ℂ) (lam : Fin m → ℤ) : ℂ :=
  q ^ (-borelModulusExp lam)

/-- The half-modulus character $\delta_{B_m}^{1/2}(\varpi^\lambda) = (q^{1/2})^{-E_m(\lambda)}$. -/
noncomputable def borelModulusHalf {m : ℕ} (qHalf : ℂ) (lam : Fin m → ℤ) : ℂ :=
  qHalf ^ (-borelModulusExp lam)

/-- The Iwasawa torus Haar weight $\delta_{B_m}^{-1}(\varpi^\lambda) = q^{E_m(\lambda)}$ on
$N_m(F_v) \backslash \mathrm{GL}_m(F_v) / \mathrm{GL}_m(\mathcal{O}_v)$. -/
noncomputable def iwasawaTorusWeight {m : ℕ} (q : ℂ) (lam : Fin m → ℤ) : ℂ :=
  q ^ borelModulusExp lam

/-- Evaluation of `borelModulus` at the zero coweight. -/
@[simp] theorem borelModulus_zero (m : ℕ) (q : ℂ) : borelModulus q (0 : Fin m → ℤ) = 1 := by
  simp [borelModulus]

/-- Evaluation of `borelModulusHalf` at the zero coweight. -/
@[simp] theorem borelModulusHalf_zero (m : ℕ) (qHalf : ℂ) :
    borelModulusHalf qHalf (0 : Fin m → ℤ) = 1 := by
  simp [borelModulusHalf]

/-- Evaluation of `iwasawaTorusWeight` at the zero coweight. -/
@[simp] theorem iwasawaTorusWeight_zero (m : ℕ) (q : ℂ) :
    iwasawaTorusWeight q (0 : Fin m → ℤ) = 1 := by
  simp [iwasawaTorusWeight]

/-- Central-shift invariance of `borelModulusHalf`. -/
@[simp] theorem borelModulusHalf_centralShift {m : ℕ} (qHalf : ℂ) (c : ℤ) (lam : Fin m → ℤ) :
    borelModulusHalf qHalf (centralShift c lam) = borelModulusHalf qHalf lam := by
  simp [borelModulusHalf]

/-- Squaring `borelModulusHalf` recovers `borelModulus` at $q = (q^{1/2})^2$. -/
theorem borelModulusHalf_sq {m : ℕ} {qHalf : ℂ} (hq : qHalf ≠ 0) (lam : Fin m → ℤ) :
    borelModulusHalf qHalf lam * borelModulusHalf qHalf lam = borelModulus (qHalf ^ 2) lam := by
  unfold borelModulusHalf borelModulus
  rw [← zpow_add₀ hq, ← zpow_natCast qHalf 2, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- `iwasawaTorusWeight` and `borelModulus` are multiplicative inverses for $q \ne 0$. -/
theorem iwasawaTorusWeight_mul_borelModulus {m : ℕ} {q : ℂ} (hq : q ≠ 0) (lam : Fin m → ℤ) :
    iwasawaTorusWeight q lam * borelModulus q lam = 1 := by
  unfold iwasawaTorusWeight borelModulus
  rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero]

/-- **All-rank Rankin--Selberg Borel-modulus cancellation**:
$\delta_{B_n}^{-1}(\varpi^\lambda) \delta_{B_{n + 1}}^{1/2}(\varpi^{(\lambda, 0)})
 \delta_{B_n}^{1/2}(\varpi^\lambda) = (q^{1/2})^{-|\lambda|}$. -/
theorem borelModulus_rankinSelberg_eq {n : ℕ} {qHalf : ℂ} (hq : qHalf ≠ 0) (lam : Fin n → ℤ) :
    iwasawaTorusWeight (qHalf ^ 2) lam *
      borelModulusHalf qHalf (mirabolicExtend lam) *
      borelModulusHalf qHalf lam = qHalf ^ (-coweightDegree lam) := by
  unfold iwasawaTorusWeight borelModulusHalf
  rw [← zpow_natCast qHalf 2, ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 1
  rw [borelModulusExp_mirabolicExtend]
  push_cast
  ring

/-- **All-rank mirabolic Borel-modulus cancellation**:
$\delta_{B_n}^{-1}(\varpi^\mu) \delta_{B_{n + 1}}^{1/2}(\varpi^{(\mu, 0)})^2 =
 (q^{1/2}^2)^{-|\mu|}$. -/
theorem borelModulus_mirabolic_eq {n : ℕ} {qHalf : ℂ} (hq : qHalf ≠ 0) (mu : Fin n → ℤ) :
    iwasawaTorusWeight (qHalf ^ 2) mu *
      borelModulusHalf qHalf (mirabolicExtend mu) *
      borelModulusHalf qHalf (mirabolicExtend mu) = (qHalf ^ 2) ^ (-coweightDegree mu) := by
  have hq2 : qHalf ^ 2 ≠ 0 := pow_ne_zero 2 hq
  rw [mul_assoc, borelModulusHalf_sq hq]
  unfold iwasawaTorusWeight borelModulus
  rw [← zpow_add₀ hq2]
  congr 1
  rw [borelModulusExp_mirabolicExtend]
  ring

/-- Relation between the $\mathrm{GL}_{n + 1}$ and $\mathrm{GL}_n$ Iwasawa torus weights on
mirabolic coweights via $|\det \varpi^\mu|_v = q^{-|\mu|}$. -/
theorem iwasawaTorusWeight_mirabolicExtend_mul_det {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    (mu : Fin n → ℤ) :
    iwasawaTorusWeight q (mirabolicExtend mu) * q ^ (-coweightDegree mu) =
      iwasawaTorusWeight q mu := by
  unfold iwasawaTorusWeight
  rw [← zpow_add₀ hq, borelModulusExp_mirabolicExtend]
  congr 1
  ring

/-- Concrete evaluations of `borelModulus`, `borelModulusHalf`, and `iwasawaTorusWeight` at
$q = 9$ ($q^{1/2} = 3$) in ranks $2$ and $3$. -/
theorem borelModulus_concrete_examples :
    borelModulus 9 (![2, 1] : Fin 2 → ℤ) = 1 / 9 ∧
      borelModulus 9 (![3, 1] : Fin 2 → ℤ) = 1 / 81 ∧
      borelModulusHalf 3 (![2, 1] : Fin 2 → ℤ) = 1 / 3 ∧
      borelModulusHalf 3 (![2, 1, 0] : Fin 3 → ℤ) = 1 / 81 ∧
      iwasawaTorusWeight 9 (![2, 1] : Fin 2 → ℤ) = 9 ∧
      iwasawaTorusWeight 9 (![3, 1] : Fin 2 → ℤ) = 81 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [borelModulus, borelModulusExp, Fin.sum_univ_two]
  · norm_num [borelModulus, borelModulusExp, Fin.sum_univ_two]
  · norm_num [borelModulusHalf, borelModulusExp, Fin.sum_univ_two]
  · norm_num [borelModulusHalf, borelModulusExp, Fin.sum_univ_three]
  · norm_num [iwasawaTorusWeight, borelModulusExp, Fin.sum_univ_two]
  · norm_num [iwasawaTorusWeight, borelModulusExp, Fin.sum_univ_two]

end BorelModulus

/-! ### Shintani--Casselman--Shalika spherical Whittaker function and Schur specializations -/

section ShintaniWhittaker

/-- Contragredient Satake parameter $\alpha^\vee = (\alpha_0^{-1}, \dots, \alpha_{m - 1}^{-1})$. -/
noncomputable def satakeDual {m : ℕ} (alpha : Fin m → ℂ) : Fin m → ℂ :=
  fun i ↦ (alpha i)⁻¹

/-- Coordinate evaluation of `satakeDual`. -/
@[simp] theorem satakeDual_apply {m : ℕ} (alpha : Fin m → ℂ) (i : Fin m) :
    satakeDual alpha i = (alpha i)⁻¹ :=
  rfl

/-- `satakeDual` is an involution on $\mathbb{C}^m$. -/
@[simp] theorem satakeDual_satakeDual {m : ℕ} (alpha : Fin m → ℂ) :
    satakeDual (satakeDual alpha) = alpha := by
  ext i
  simp [satakeDual]

/-- Product of `satakeDual` equals the inverse of the product of Satake parameters. -/
theorem prod_satakeDual {m : ℕ} (alpha : Fin m → ℂ) :
    (∏ i : Fin m, satakeDual alpha i) = (∏ i : Fin m, alpha i)⁻¹ := by
  simp [satakeDual, prod_inv_distrib]

/-- Concrete evaluations of `satakeDual` in ranks $2$ and $3$. -/
theorem satakeDual_concrete_examples :
    satakeDual (![2, 4] : Fin 2 → ℂ) 0 = 1 / 2 ∧
      satakeDual (![2, 4, 5] : Fin 3 → ℂ) 2 = 1 / 5 :=
  ⟨by norm_num [satakeDual], by norm_num [satakeDual]⟩

/-- **Shintani--Casselman--Shalika spherical Whittaker function** on
$A_m(F_v) / A_m(\mathcal{O}_v) \simeq \mathbb{Z}^m$:
$W^\circ(\lambda) = \delta_{B_m}^{1/2}(\varpi^\lambda) S_\lambda(\alpha)$ for
$\lambda \in \Lambda_m^+$ and $0$ otherwise. -/
noncomputable def shintaniWhittaker {m : ℕ} (S : (Fin m → ℤ) → (Fin m → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin m → ℂ) (lam : Fin m → ℤ) : ℂ :=
  @ite _ (IsDominantCoweight lam) (Classical.propDecidable _)
    (borelModulusHalf qHalf lam * S lam alpha) 0

/-- Evaluation of `shintaniWhittaker` on dominant coweights $\lambda \in \Lambda_m^+$. -/
theorem shintaniWhittaker_of_dominant {m : ℕ} (S : (Fin m → ℤ) → (Fin m → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin m → ℂ) {lam : Fin m → ℤ} (hlam : IsDominantCoweight lam) :
    shintaniWhittaker S qHalf alpha lam = borelModulusHalf qHalf lam * S lam alpha := by
  unfold shintaniWhittaker
  exact ite_eq_left hlam

/-- **Casselman--Shalika support vanishing**: `shintaniWhittaker` vanishes outside $\Lambda_m^+$. -/
theorem shintaniWhittaker_eq_zero_of_not_dominant {m : ℕ}
    (S : (Fin m → ℤ) → (Fin m → ℂ) → ℂ) (qHalf : ℂ) (alpha : Fin m → ℂ) {lam : Fin m → ℤ}
    (hlam : ¬ IsDominantCoweight lam) :
    shintaniWhittaker S qHalf alpha lam = 0 := by
  unfold shintaniWhittaker
  exact ite_eq_right hlam

/-- **Unramified Whittaker normalization**: $W^\circ(0) = 1$ whenever $S_0(\alpha) = 1$. -/
theorem shintaniWhittaker_zero {m : ℕ} (S : (Fin m → ℤ) → (Fin m → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin m → ℂ) (hS0 : S 0 alpha = 1) :
    shintaniWhittaker S qHalf alpha 0 = 1 := by
  rw [shintaniWhittaker_of_dominant S qHalf alpha (isDominantCoweight_zero m),
    borelModulusHalf_zero, one_mul, hS0]

/-- **Central-shift equivariance** of `shintaniWhittaker`:
$W^\circ(\lambda + c\mathbf{1}) = (\prod_i \alpha_i)^c W^\circ(\lambda)$. -/
theorem shintaniWhittaker_centralShift {m : ℕ} (S : (Fin m → ℤ) → (Fin m → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin m → ℂ) (c : ℤ) (lam : Fin m → ℤ)
    (hS : S (centralShift c lam) alpha = (∏ i : Fin m, alpha i) ^ c * S lam alpha) :
    shintaniWhittaker S qHalf alpha (centralShift c lam) =
      (∏ i : Fin m, alpha i) ^ c * shintaniWhittaker S qHalf alpha lam := by
  by_cases hdom : IsDominantCoweight lam
  · rw [shintaniWhittaker_of_dominant S qHalf alpha
        ((isDominantCoweight_centralShift_iff c lam).mpr hdom),
      shintaniWhittaker_of_dominant S qHalf alpha hdom, borelModulusHalf_centralShift, hS]
    ring
  · rw [shintaniWhittaker_eq_zero_of_not_dominant S qHalf alpha
        (mt (isDominantCoweight_centralShift_iff c lam).mp hdom),
      shintaniWhittaker_eq_zero_of_not_dominant S qHalf alpha hdom, mul_zero]

/-- On mirabolic extensions $(\mu, 0)$, `shintaniWhittaker` vanishes unless
$\mu \in \Lambda_{n, \ge 0}^+$. -/
theorem shintaniWhittaker_mirabolicExtend_eq_zero_of_not_nonneg {n : ℕ}
    (S : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ) (qHalf : ℂ)
    (alpha : Fin (n + 1) → ℂ) {mu : Fin n → ℤ} (hmu : ¬ IsNonnegDominantCoweight mu) :
    shintaniWhittaker S qHalf alpha (mirabolicExtend mu) = 0 :=
  shintaniWhittaker_eq_zero_of_not_dominant S qHalf alpha
    (mt isDominantCoweight_mirabolicExtend_iff.mp hmu)

/-- Canonical central-character lift extending any partition polynomial family
`P : (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℂ) → ℂ` to all integer coweights $\mathbb{Z}^{m + 1}$. -/
noncomputable def coweightSchurLift {m : ℕ}
    (P : (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℂ) → ℂ)
    (lam : Fin (m + 1) → ℤ) (alpha : Fin (m + 1) → ℂ) : ℂ :=
  (∏ i : Fin (m + 1), alpha i) ^ (lam (Fin.last m)) *
    P (fun i ↦ (lam i - lam (Fin.last m)).toNat) alpha

/-- Definitional expansion of `coweightSchurLift`. -/
theorem coweightSchurLift_def {m : ℕ}
    (P : (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℂ) → ℂ)
    (lam : Fin (m + 1) → ℤ) (alpha : Fin (m + 1) → ℂ) :
    coweightSchurLift P lam alpha =
      (∏ i : Fin (m + 1), alpha i) ^ (lam (Fin.last m)) *
        P (fun i ↦ (lam i - lam (Fin.last m)).toNat) alpha :=
  rfl

/-- Automatic central-shift equivariance of `coweightSchurLift` for nonzero $\alpha_i$. -/
theorem coweightSchurLift_centralShift {m : ℕ}
    (P : (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℂ) → ℂ)
    {alpha : Fin (m + 1) → ℂ} (halpha : ∀ i : Fin (m + 1), alpha i ≠ 0)
    (c : ℤ) (lam : Fin (m + 1) → ℤ) :
    coweightSchurLift P (centralShift c lam) alpha =
      (∏ i : Fin (m + 1), alpha i) ^ c * coweightSchurLift P lam alpha := by
  have hprod : (∏ i : Fin (m + 1), alpha i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ halpha i
  unfold coweightSchurLift
  have hdiff :
      (fun i : Fin (m + 1) ↦ (centralShift c lam i - centralShift c lam (Fin.last m)).toNat) =
        fun i : Fin (m + 1) ↦ (lam i - lam (Fin.last m)).toNat := by
    ext i
    simp [centralShift]
  rw [hdiff, centralShift_apply, zpow_add₀ hprod]
  ring

/-- Evaluation of `coweightSchurLift` on mirabolic extensions $(\mu, 0)$. -/
theorem coweightSchurLift_mirabolicExtend {n : ℕ}
    (P : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℂ) → ℂ)
    (mu : Fin n → ℤ) (alpha : Fin (n + 1) → ℂ) :
    coweightSchurLift P (mirabolicExtend mu) alpha =
      P (fun i ↦ (mirabolicExtend mu i).toNat) alpha := by
  unfold coweightSchurLift
  rw [mirabolicExtend_last, zpow_zero, one_mul]
  congr 1
  ext i
  simp

/-- Concrete evaluations of `coweightSchurLift`. -/
theorem coweightSchurLift_concrete_examples :
    coweightSchurLift (fun _ _ ↦ 1) (![3, 2] : Fin 2 → ℤ) (![2, 5] : Fin 2 → ℂ) = 100 ∧
      coweightSchurLift (fun nu alpha ↦ alpha 0 ^ nu 0) (![2, 0] : Fin 2 → ℤ)
        (![3, 1] : Fin 2 → ℂ) = 9 := by
  constructor
  · simp [coweightSchurLift, Fin.prod_univ_two]
    norm_num
  · simp [coweightSchurLift, Fin.prod_univ_two]
    norm_num

/-- Rank-$1$ Schur character $S_{(\lambda_0)}(\alpha_0) = \alpha_0^{\lambda_0}$ on
$\mathrm{GL}_1$. -/
noncomputable def schurRankOne (lam : Fin 1 → ℤ) (alpha : Fin 1 → ℂ) : ℂ :=
  (alpha 0) ^ (lam 0)

/-- Definitional expansion of `schurRankOne`. -/
theorem schurRankOne_def (lam : Fin 1 → ℤ) (alpha : Fin 1 → ℂ) :
    schurRankOne lam alpha = (alpha 0) ^ (lam 0) :=
  rfl

/-- Evaluation of `schurRankOne` at the zero coweight. -/
@[simp] theorem schurRankOne_zero (alpha : Fin 1 → ℂ) : schurRankOne 0 alpha = 1 := by
  simp [schurRankOne]

/-- Central-shift equivariance of `schurRankOne` for $\alpha_0 \ne 0$. -/
theorem schurRankOne_centralShift {alpha : Fin 1 → ℂ} (ha : alpha 0 ≠ 0)
    (c : ℤ) (lam : Fin 1 → ℤ) :
    schurRankOne (centralShift c lam) alpha =
      (∏ i : Fin 1, alpha i) ^ c * schurRankOne lam alpha := by
  simp only [schurRankOne, centralShift_apply, Fin.prod_univ_one]
  rw [zpow_add₀ ha]
  ring

/-- Concrete evaluations of `schurRankOne`. -/
theorem schurRankOne_concrete_examples :
    schurRankOne (![3] : Fin 1 → ℤ) (![2] : Fin 1 → ℂ) = 8 ∧
      schurRankOne (![-2] : Fin 1 → ℤ) (![2] : Fin 1 → ℂ) = 1 / 4 :=
  ⟨by norm_num [schurRankOne], by norm_num [schurRankOne]⟩

/-- Complete homogeneous symmetric polynomial $h_k(x, y) = \sum_{j = 0}^k x^j y^{k - j}$ in two
variables, valid for all $x, y \in \mathbb{C}$ (including $x = y$). -/
def homogSymTwo (k : ℕ) (x y : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1), x ^ j * y ^ (k - j)

/-- Definitional expansion of `homogSymTwo`. -/
theorem homogSymTwo_def (k : ℕ) (x y : ℂ) :
    homogSymTwo k x y = ∑ j ∈ range (k + 1), x ^ j * y ^ (k - j) :=
  rfl

/-- At degree $0$, $h_0(x, y) = 1$. -/
@[simp] theorem homogSymTwo_zero (x y : ℂ) : homogSymTwo 0 x y = 1 := by
  simp [homogSymTwo]

/-- At degree $1$, $h_1(x, y) = x + y$. -/
theorem homogSymTwo_one (x y : ℂ) : homogSymTwo 1 x y = x + y := by
  simp [homogSymTwo, sum_range_succ]
  ring

/-- Symmetry $h_k(x, y) = h_k(y, x)$ of `homogSymTwo`. -/
theorem homogSymTwo_comm (k : ℕ) (x y : ℂ) : homogSymTwo k x y = homogSymTwo k y x := by
  unfold homogSymTwo
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm]

/-- Classical difference identity $(x - y) h_k(x, y) = x^{k + 1} - y^{k + 1}$. -/
theorem mul_sub_homogSymTwo (k : ℕ) (x y : ℂ) :
    (x - y) * homogSymTwo k x y = x ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero => simp [homogSymTwo]
  | succ d ih =>
    have hrec : homogSymTwo (d + 1) x y = y * homogSymTwo d x y + x ^ (d + 1) := by
      unfold homogSymTwo
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show d + 1 - j = (d - j) + 1 by omega, pow_succ]
      ring
    rw [hrec, mul_add]
    linear_combination y * ih

/-- Inversion scaling $h_k(x^{-1}, y^{-1}) = (x y)^{-k} h_k(x, y)$ for $x, y \ne 0$. -/
theorem homogSymTwo_inv {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    homogSymTwo k x⁻¹ y⁻¹ = (x * y)⁻¹ ^ k * homogSymTwo k x y := by
  unfold homogSymTwo
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_inv, mul_pow]
  have hxj : x ^ j ≠ 0 := pow_ne_zero j hx
  have hyj : y ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hy
  have hxk : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  have hyk : y ^ k = y ^ j * y ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [inv_pow, inv_pow, inv_pow, inv_pow, hxk, hyk]
  field_simp

/-- Rank-$2$ Schur Laurent polynomial
$S_{(\lambda_0, \lambda_1)}(\alpha_0, \alpha_1) =
 (\alpha_0 \alpha_1)^{\lambda_1} h_{\lambda_0 - \lambda_1}(\alpha_0, \alpha_1)$
for $\lambda_0 \ge \lambda_1$ (and $0$ otherwise). -/
noncomputable def schurRankTwo (lam : Fin 2 → ℤ) (alpha : Fin 2 → ℂ) : ℂ :=
  if lam 1 ≤ lam 0 then
    (alpha 0 * alpha 1) ^ (lam 1) * homogSymTwo (lam 0 - lam 1).toNat (alpha 0) (alpha 1)
  else 0

/-- Definitional expansion of `schurRankTwo`. -/
theorem schurRankTwo_def (lam : Fin 2 → ℤ) (alpha : Fin 2 → ℂ) :
    schurRankTwo lam alpha =
      if lam 1 ≤ lam 0 then
        (alpha 0 * alpha 1) ^ (lam 1) * homogSymTwo (lam 0 - lam 1).toNat (alpha 0) (alpha 1)
      else 0 :=
  rfl

/-- Evaluation of `schurRankTwo` at the zero coweight. -/
@[simp] theorem schurRankTwo_zero (alpha : Fin 2 → ℂ) : schurRankTwo 0 alpha = 1 := by
  simp [schurRankTwo]

/-- Evaluation of `schurRankTwo` on mirabolic extensions `mirabolicExtend ![k]` ($k \ge 0$). -/
theorem schurRankTwo_mirabolic_nat (k : ℕ) (alpha : Fin 2 → ℂ) :
    schurRankTwo (mirabolicExtend (![(k : ℤ)] : Fin 1 → ℤ)) alpha =
      homogSymTwo k (alpha 0) (alpha 1) := by
  unfold schurRankTwo
  have h0 : mirabolicExtend (![(k : ℤ)] : Fin 1 → ℤ) 0 = (k : ℤ) := rfl
  have h1 : mirabolicExtend (![(k : ℤ)] : Fin 1 → ℤ) 1 = 0 := rfl
  rw [h0, h1, ite_eq_left (Nat.cast_nonneg k), zpow_zero, one_mul, sub_zero, Int.toNat_natCast]

/-- Central-shift equivariance of `schurRankTwo` for $\alpha_0, \alpha_1 \ne 0$. -/
theorem schurRankTwo_centralShift {alpha : Fin 2 → ℂ} (ha0 : alpha 0 ≠ 0) (ha1 : alpha 1 ≠ 0)
    (c : ℤ) (lam : Fin 2 → ℤ) :
    schurRankTwo (centralShift c lam) alpha =
      (∏ i : Fin 2, alpha i) ^ c * schurRankTwo lam alpha := by
  have hprod : alpha 0 * alpha 1 ≠ 0 := mul_ne_zero ha0 ha1
  unfold schurRankTwo
  simp only [centralShift_apply, Fin.prod_univ_two, add_sub_add_right_eq_sub]
  by_cases hle : lam 1 ≤ lam 0
  · rw [ite_eq_left (by omega : lam 1 + c ≤ lam 0 + c), ite_eq_left hle, zpow_add₀ hprod]
    ring
  · rw [ite_eq_right (by omega : ¬ (lam 1 + c ≤ lam 0 + c)), ite_eq_right hle, mul_zero]

/-- Concrete evaluations of `schurRankTwo` and `homogSymTwo`. -/
theorem schurRankTwo_concrete_examples :
    homogSymTwo 2 2 3 = 19 ∧
      schurRankTwo (![2, 0] : Fin 2 → ℤ) (![2, 3] : Fin 2 → ℂ) = 19 ∧
      schurRankTwo (![2, 1] : Fin 2 → ℤ) (![2, 3] : Fin 2 → ℂ) = 30 :=
  ⟨by norm_num [homogSymTwo, sum_range_succ],
   by norm_num [schurRankTwo, homogSymTwo, sum_range_succ],
   by norm_num [schurRankTwo, homogSymTwo, sum_range_succ]⟩

/-- Rank-$3$ Schur Laurent polynomial
$S_{(\lambda_0, \lambda_1, \lambda_2)}(\alpha_0, \alpha_1, \alpha_2)$ defined via Gelfand--Tsetlin
branching along $\mathrm{GL}_2 \subset \mathrm{GL}_3$ for dominant coweights. -/
noncomputable def schurRankThree (lam : Fin 3 → ℤ) (alpha : Fin 3 → ℂ) : ℂ :=
  if lam 2 ≤ lam 1 ∧ lam 1 ≤ lam 0 then
    let d0 := (lam 0 - lam 2).toNat
    let d1 := (lam 1 - lam 2).toNat
    (alpha 0 * alpha 1 * alpha 2) ^ (lam 2) *
      ∑ u ∈ Icc d1 d0, ∑ v ∈ range (d1 + 1),
        (alpha 2) ^ ((d0 + d1) - (u + v)) *
          ((alpha 0 * alpha 1) ^ v * homogSymTwo (u - v) (alpha 0) (alpha 1))
  else 0

/-- Evaluation of `schurRankThree` at the zero coweight. -/
@[simp] theorem schurRankThree_zero (alpha : Fin 3 → ℂ) : schurRankThree 0 alpha = 1 := by
  unfold schurRankThree
  simp

/-- Standard representation character on $\mathrm{GL}_3$:
$S_{(1, 0, 0)}(\alpha_0, \alpha_1, \alpha_2) = \alpha_0 + \alpha_1 + \alpha_2$. -/
theorem schurRankThree_one_zero_zero (alpha : Fin 3 → ℂ) :
    schurRankThree (![1, 0, 0] : Fin 3 → ℤ) alpha = alpha 0 + alpha 1 + alpha 2 := by
  unfold schurRankThree
  have hcond : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by omega
  change (if (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 then
      (alpha 0 * alpha 1 * alpha 2) ^ (0 : ℤ) *
        ∑ u ∈ Icc 0 1, ∑ v ∈ range 1,
          (alpha 2) ^ (1 - (u + v)) *
            ((alpha 0 * alpha 1) ^ v * homogSymTwo (u - v) (alpha 0) (alpha 1))
    else 0) = alpha 0 + alpha 1 + alpha 2
  rw [ite_eq_left hcond, show Icc (0 : ℕ) 1 = {0, 1} by decide]
  simp [homogSymTwo_one]
  ring

/-- Central-shift equivariance of `schurRankThree` for $\alpha_0, \alpha_1, \alpha_2 \ne 0$. -/
theorem schurRankThree_centralShift {alpha : Fin 3 → ℂ}
    (ha0 : alpha 0 ≠ 0) (ha1 : alpha 1 ≠ 0) (ha2 : alpha 2 ≠ 0)
    (c : ℤ) (lam : Fin 3 → ℤ) :
    schurRankThree (centralShift c lam) alpha =
      (∏ i : Fin 3, alpha i) ^ c * schurRankThree lam alpha := by
  have hprod : alpha 0 * alpha 1 * alpha 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha0 ha1) ha2
  unfold schurRankThree
  simp only [centralShift_apply, Fin.prod_univ_three, add_sub_add_right_eq_sub, ← mul_assoc]
  by_cases hdom : lam 2 ≤ lam 1 ∧ lam 1 ≤ lam 0
  · rw [ite_eq_left (by omega : lam 2 + c ≤ lam 1 + c ∧ lam 1 + c ≤ lam 0 + c),
      ite_eq_left hdom, zpow_add₀ hprod]
    ring
  · rw [ite_eq_right (by omega : ¬ (lam 2 + c ≤ lam 1 + c ∧ lam 1 + c ≤ lam 0 + c)),
      ite_eq_right hdom, mul_zero]

/-- Concrete Shintani--Casselman--Shalika Whittaker evaluations across ranks $1$, $2$, and $3$. -/
theorem shintaniWhittaker_concrete_examples :
    shintaniWhittaker schurRankOne 3 (![2] : Fin 1 → ℂ) (![2] : Fin 1 → ℤ) = 4 ∧
      shintaniWhittaker schurRankTwo 3 (![2, 3] : Fin 2 → ℂ) (![1, 0] : Fin 2 → ℤ) = 5 / 3 ∧
      shintaniWhittaker schurRankTwo 3 (![2, 3] : Fin 2 → ℂ) (![0, 1] : Fin 2 → ℤ) = 0 ∧
      shintaniWhittaker schurRankThree 3 (![1, 2, 3] : Fin 3 → ℂ) (![1, 0, 0] : Fin 3 → ℤ) =
        2 / 3 ∧
      schurRankThree (0 : Fin 3 → ℤ) (![1, 2, 3] : Fin 3 → ℂ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, schurRankThree_zero _⟩
  · rw [shintaniWhittaker_of_dominant _ _ _ (isDominantCoweight_fin_one _)]
    norm_num [borelModulusHalf, borelModulusExp, schurRankOne]
  · rw [shintaniWhittaker_of_dominant _ _ _ (by simp)]
    norm_num [borelModulusHalf, borelModulusExp, schurRankTwo, Fin.sum_univ_two, homogSymTwo_one]
  · exact shintaniWhittaker_eq_zero_of_not_dominant _ _ _ (by simp)
  · rw [shintaniWhittaker_of_dominant _ _ _ (by simp), schurRankThree_one_zero_zero]
    norm_num [borelModulusHalf, borelModulusExp, Fin.sum_univ_three]

/-- **Sharpness of Weyl-chamber support condition**: unlike the Weyl-symmetric character
$h_1(\alpha_0, \alpha_1)$, the spherical Whittaker function is strictly asymmetric under permuting
$(1, 0) \mapsto (0, 1)$ ($5 / 3 \ne 0$). -/
theorem shintaniWhittaker_weylAsymmetry_sharpness :
    shintaniWhittaker schurRankTwo 3 (![2, 3] : Fin 2 → ℂ) (![1, 0] : Fin 2 → ℤ) ≠
      shintaniWhittaker schurRankTwo 3 (![2, 3] : Fin 2 → ℂ) (![0, 1] : Fin 2 → ℤ) := by
  rw [shintaniWhittaker_concrete_examples.2.1, shintaniWhittaker_concrete_examples.2.2.1]
  norm_num

end ShintaniWhittaker

end UnitaryShimura.MacdonaldBesselIntegral.WhittakerUnfold
