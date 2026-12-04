module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain

/-!
# Osculating Flags, Two-Plane Schubert Cycles, and Wronskian Rigidity

This module develops the osculating complete flag of the polynomial space $K[X]_{< n}$ at a point
$p \in K$, two-plane Schubert cycles relative to an arbitrary complete flag over a division ring,
and the Eisenbud--Harris Wronskian method for intersections of osculating Schubert cycles.

## Main declarations

- `Polynomial.osculatingSubspace`, `Polynomial.mem_osculatingSubspace_iff`,
  `Polynomial.osculatingSubspace_zero`, `Polynomial.osculatingSubspace_last`,
  `Polynomial.monotone_osculatingSubspace`, `Polynomial.finrank_osculatingSubspace`
- `Polynomial.osculatingFlag`, `Polynomial.osculatingFlag_subspace`,
  `Polynomial.mem_osculatingFlag_subspace_iff`
- `Module.schubertCycle`, `Module.mem_schubertCycle_iff`, `Module.schubertCycle_anti`,
  `Module.schubertCycle_zero_zero`, `Module.schubertCycle_top`
- `Polynomial.pow_dvd_wronskian_of_pow_dvd`, `Polynomial.wronskian_linear_comb`,
  `Polynomial.wronskian_mul_left`, `Polynomial.pow_dvd_wronskian_of_mem_osculatingSchubert`,
  `Polynomial.wronskian_ne_zero_iff_linearIndependent`,
  `Polynomial.wronskian_ne_zero_of_linearIndependent`,
  `Polynomial.degree_wronskian_le_of_mem_degreeLT`,
  `Polynomial.natDegree_wronskian_le_of_mem_degreeLT`
- `Polynomial.osculatingSchubert_iInter_eq_empty_of_gt`,
  `Polynomial.exists_wronskian_eq_C_mul_prod_of_mem_osculatingSchubert`
- `Polynomial.exists_mem_osculatingSchubert_rat_four`,
  `Polynomial.exists_not_mem_osculatingSchubert_rat_four`
-/

@[expose] public section

open scoped Polynomial

/-! ### Osculating complete flag of $K[X]_{< n}$ -/

namespace Polynomial

section OsculatingFlag

variable (K : Type*) [Field K] (n : ℕ) (p : K)

/-- The $i$-th osculating subspace of $K[X]_{< n}$ at $p \in K$, consisting of polynomials
$f \in K[X]_{< n}$ divisible by $(X - p)^{n - i}$. -/
def osculatingSubspace (i : Fin (n + 1)) : Submodule K (Polynomial.degreeLT K n) where
  carrier := {f | (X - C p) ^ (n - i.val) ∣ (f : K[X])}
  zero_mem' := dvd_zero _
  add_mem' := fun ha hb ↦ dvd_add ha hb
  smul_mem' c f hf := by
    change (X - C p) ^ (n - i.val) ∣ c • (f : K[X])
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hf (C c)

variable {K n p}

/-- Membership in `Polynomial.osculatingSubspace` is divisibility by $(X - p)^{n - i}$. -/
@[simp, grind =]
theorem mem_osculatingSubspace_iff {i : Fin (n + 1)} {f : Polynomial.degreeLT K n} :
    f ∈ osculatingSubspace K n p i ↔ (X - C p) ^ (n - i.val) ∣ (f : K[X]) :=
  Iff.rfl

private theorem degree_X_sub_C_pow (p : K) (k : ℕ) :
    ((X - C p) ^ k).degree = (k : WithBot ℕ) := by
  have hmon : ((X - C p) ^ k).Monic := (Polynomial.monic_X_sub_C p).pow k
  rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C, mul_one]

variable (K n p)

/-- The $0$-th osculating subspace of $K[X]_{< n}$ at $p$ is $\bot$. -/
@[simp]
theorem osculatingSubspace_zero : osculatingSubspace K n p 0 = ⊥ := by
  ext f
  simp only [mem_osculatingSubspace_iff, Fin.val_zero, Nat.sub_zero, Submodule.mem_bot]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hf ↦ hf ▸ dvd_zero _⟩
  by_contra hf
  have hf0 : (f : K[X]) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by rw [hq, h0, mul_zero])
  have hle : (n : WithBot ℕ) ≤ (f : K[X]).degree := by
    rw [hq, Polynomial.degree_mul, degree_X_sub_C_pow]
    simpa [add_comm] using add_le_add_left (Polynomial.zero_le_degree_iff.mpr hq0) (n : WithBot ℕ)
  exact not_lt_of_ge hle (Polynomial.mem_degreeLT.mp f.2)

/-- The $n$-th osculating subspace of $K[X]_{< n}$ at $p$ is $\top$. -/
@[simp]
theorem osculatingSubspace_last : osculatingSubspace K n p (Fin.last n) = ⊤ := by
  ext f; simp [Fin.val_last]

/-- The osculating subspaces form a monotone chain $F_0 \le F_1 \le \dots \le F_n$. -/
theorem monotone_osculatingSubspace : Monotone (osculatingSubspace K n p) :=
  fun _ _ hij _ hf ↦ dvd_trans (pow_dvd_pow (X - C p) (Nat.sub_le_sub_left hij n)) hf

private noncomputable def osculatingMulEquiv (i : Fin (n + 1)) :
    Polynomial.degreeLT K i.val ≃ₗ[K] osculatingSubspace K n p i where
  toFun g :=
    ⟨⟨(X - C p) ^ (n - i.val) * (g : K[X]), by
      rw [Polynomial.mem_degreeLT]
      by_cases hg : (g : K[X]) = 0
      · rw [hg, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
      · rw [Polynomial.degree_mul, degree_X_sub_C_pow]
        calc
          ((n - i.val : ℕ) : WithBot ℕ) + (g : K[X]).degree
              < ((n - i.val : ℕ) : WithBot ℕ) + (i.val : WithBot ℕ) :=
            WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp g.2)
          _ = (((n - i.val) + i.val : ℕ) : WithBot ℕ) := by norm_cast
          _ = (n : WithBot ℕ) := by rw [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]⟩,
      dvd_mul_right _ _⟩
  map_add' g₁ g₂ := Subtype.ext (Subtype.ext (by
    change (X - C p) ^ (n - i.val) * ((g₁ : K[X]) + (g₂ : K[X])) =
      (X - C p) ^ (n - i.val) * (g₁ : K[X]) + (X - C p) ^ (n - i.val) * (g₂ : K[X])
    ring))
  map_smul' c g := Subtype.ext (Subtype.ext (by
    change (X - C p) ^ (n - i.val) * (c • (g : K[X])) =
      c • ((X - C p) ^ (n - i.val) * (g : K[X]))
    simp only [Polynomial.smul_eq_C_mul]; ring))
  invFun f :=
    ⟨(f.1 : K[X]) / ((X - C p) ^ (n - i.val)), by
      rcases f.2 with ⟨q, hq⟩
      have hne := ((Polynomial.monic_X_sub_C p).pow (n - i.val)).ne_zero
      rw [hq, mul_div_cancel_left₀ q hne, Polynomial.mem_degreeLT]
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe i.val
      · have hf_lt : (f.1 : K[X]).degree < (n : WithBot ℕ) := Polynomial.mem_degreeLT.mp f.1.2
        rw [hq, Polynomial.degree_mul, degree_X_sub_C_pow] at hf_lt
        have hsum : (((n - i.val : ℕ) : WithBot ℕ) + (i.val : WithBot ℕ)) = (n : WithBot ℕ) := by
          norm_cast; exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
        rw [← hsum] at hf_lt
        exact (WithBot.add_lt_add_iff_left WithBot.coe_ne_bot).mp hf_lt⟩
  left_inv g := Subtype.ext <|
    mul_div_cancel_left₀ (g : K[X]) ((Polynomial.monic_X_sub_C p).pow (n - i.val)).ne_zero
  right_inv f := Subtype.ext (Subtype.ext (by
    rcases f.2 with ⟨q, hq⟩
    have hne := ((Polynomial.monic_X_sub_C p).pow (n - i.val)).ne_zero
    change (X - C p) ^ (n - i.val) * ((f.1 : K[X]) / ((X - C p) ^ (n - i.val))) = (f.1 : K[X])
    rw [hq, mul_div_cancel_left₀ q hne]))

/-- The $i$-th osculating subspace of $K[X]_{< n}$ at $p$ has dimension $i$. -/
@[simp]
theorem finrank_osculatingSubspace (i : Fin (n + 1)) :
    Module.finrank K (osculatingSubspace K n p i) = i.val := by
  rw [← (osculatingMulEquiv K n p i).finrank_eq, (Polynomial.degreeLTEquiv K i.val).finrank_eq,
    Module.finrank_fin_fun]

/-- The **osculating complete flag** of $K[X]_{< n}$ at $p \in K$, whose $i$-th subspace consists
of polynomials in $K[X]_{< n}$ divisible by $(X - p)^{n - i}$. -/
def osculatingFlag : Module.CompleteFlag K n (Polynomial.degreeLT K n) where
  subspace := osculatingSubspace K n p
  subspace_zero := osculatingSubspace_zero K n p
  subspace_last := osculatingSubspace_last K n p
  mono := monotone_osculatingSubspace K n p
  finrank_subspace := finrank_osculatingSubspace K n p

/-- The $i$-th subspace of `Polynomial.osculatingFlag` is `Polynomial.osculatingSubspace`. -/
@[simp, grind =]
theorem osculatingFlag_subspace (i : Fin (n + 1)) :
    (osculatingFlag K n p).subspace i = osculatingSubspace K n p i :=
  rfl

variable {K n p}

/-- A polynomial $f \in K[X]_{< n}$ belongs to the $i$-th subspace of the osculating flag at $p$ if
and only if $(X - p)^{n - i} \mid f$. -/
@[grind =]
theorem mem_osculatingFlag_subspace_iff {i : Fin (n + 1)} {f : Polynomial.degreeLT K n} :
    f ∈ (osculatingFlag K n p).subspace i ↔ (X - C p) ^ (n - i.val) ∣ (f : K[X]) :=
  Iff.rfl

end OsculatingFlag

end Polynomial

/-! ### Two-plane Schubert cycles relative to a complete flag -/

namespace Module

section SchubertCycle

variable {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The **two-plane Schubert cycle** $\sigma_{a, b}(F_\bullet)$ relative to a complete flag
$F_\bullet \in \mathrm{Fl}_n(V)$ consists of all $2$-dimensional $K$-subspaces $\Lambda \le V$
with $b \le a$, $a + 2 \le n$, $\Lambda \le F_{n - b}$, and $\Lambda \cap F_{n - 1 - a} \neq 0$. -/
def schubertCycle (F : CompleteFlag K n V) (a b : ℕ) : Set (Submodule K V) :=
  {Λ | Module.finrank K Λ = 2 ∧ ∃ h : b ≤ a ∧ a + 2 ≤ n,
    Λ ≤ F.subspace ⟨n - b, by omega⟩ ∧ Λ ⊓ F.subspace ⟨n - 1 - a, by omega⟩ ≠ ⊥}

/-- Characterization of membership in `Module.schubertCycle`. -/
@[simp, grind =]
theorem mem_schubertCycle_iff {F : CompleteFlag K n V} {a b : ℕ} {Λ : Submodule K V} :
    Λ ∈ schubertCycle F a b ↔
      Module.finrank K Λ = 2 ∧ ∃ h : b ≤ a ∧ a + 2 ≤ n,
        Λ ≤ F.subspace ⟨n - b, by omega⟩ ∧ Λ ⊓ F.subspace ⟨n - 1 - a, by omega⟩ ≠ ⊥ :=
  Iff.rfl

/-- Increasing either partition index $(a, b)$ within $b_1 \le a_1$ shrinks the two-plane Schubert
cycle $\sigma_{a, b}(F_\bullet)$. -/
theorem schubertCycle_anti (F : CompleteFlag K n V) {a₁ a₂ b₁ b₂ : ℕ}
    (hba₁ : b₁ ≤ a₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    schubertCycle F a₂ b₂ ⊆ schubertCycle F a₁ b₁ := by
  rintro Λ ⟨hdim, ⟨hba₂, ha₂n⟩, hle, hinf⟩
  refine ⟨hdim, ⟨hba₁, by omega⟩, hle.trans (F.mono (Fin.mk_le_mk.mpr (by omega))), fun hbot ↦ ?_⟩
  apply hinf
  exact le_bot_iff.mp <| (inf_le_inf_left Λ (F.mono (Fin.mk_le_mk.mpr (by omega)))).trans hbot.le

/-- For $n \ge 2$, the trivial Schubert cycle $\sigma_{0, 0}(F_\bullet)$ consists of all
$2$-dimensional subspaces of $V$. -/
@[simp]
theorem schubertCycle_zero_zero (F : CompleteFlag K n V) (hn : 2 ≤ n) :
    schubertCycle F 0 0 = {Λ : Submodule K V | Module.finrank K Λ = 2} := by
  ext Λ
  simp only [mem_schubertCycle_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hdim ↦ ⟨hdim, ⟨le_refl 0, by omega⟩, ?_, ?_⟩⟩
  · have hidx : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hidx, F.subspace_last]; exact le_top
  · have := F.finiteDimensional_ambient
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Λ (F.subspace ⟨n - 1 - 0, by omega⟩)
    have hsup : Module.finrank K (↥(Λ ⊔ F.subspace ⟨n - 1 - 0, by omega⟩)) ≤ n :=
      (Submodule.finrank_le _).trans F.finrank_ambient.le
    have hF : Module.finrank K (F.subspace ⟨n - 1 - 0, by omega⟩) = n - 1 := by simp
    intro hbot
    rw [hbot, finrank_bot, add_zero, hdim, hF] at hgrass
    omega

/-- For $n \ge 2$, the top-codimension two-plane Schubert cycle
$\sigma_{n - 2, n - 2}(F_\bullet)$ is the singleton $\{F_2\}$. -/
@[simp]
theorem schubertCycle_top (F : CompleteFlag K n V) (hn : 2 ≤ n) :
    schubertCycle F (n - 2) (n - 2) = {F.subspace ⟨2, by omega⟩} := by
  ext Λ
  simp only [mem_schubertCycle_iff, Set.mem_singleton_iff]
  have hidx₂ : (⟨n - (n - 2), by omega⟩ : Fin (n + 1)) = ⟨2, by omega⟩ :=
    Fin.ext (show n - (n - 2) = 2 by omega)
  have hidx₁ : (⟨n - 1 - (n - 2), by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (show n - 1 - (n - 2) = 1 by omega)
  constructor
  · rintro ⟨hdim, ⟨_, _⟩, hle, _⟩
    rw [hidx₂] at hle
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans (F.finrank_subspace ⟨2, by omega⟩).symm)
  · rintro rfl
    refine ⟨F.finrank_subspace ⟨2, by omega⟩, ⟨le_refl _, by omega⟩, by rw [hidx₂], ?_⟩
    rw [hidx₁, inf_eq_right.mpr (F.mono (Fin.mk_le_mk.mpr (by omega)))]
    intro hbot
    have h1 := F.finrank_subspace ⟨1, by omega⟩
    rw [hbot, finrank_bot] at h1
    exact absurd h1 (by simp)

end SchubertCycle

end Module

/-! ### Wronskian divisibility, scaling, and Eisenbud--Harris osculating Schubert rigidity -/

namespace Polynomial

section WronskianAlgebra

variable {R : Type*} [CommRing R]

/-- Basis-change covariance of `Polynomial.wronskian` under $2 \times 2$ scalar linear
combinations: $W(c_1 u + c_2 v, d_1 u + d_2 v) = (c_1 d_2 - c_2 d_1) \, W(u, v)$. -/
theorem wronskian_linear_comb (c₁ c₂ d₁ d₂ : R) (u v : R[X]) :
    wronskian (c₁ • u + c₂ • v) (d₁ • u + d₂ • v) =
      C (c₁ * d₂ - c₂ * d₁) * wronskian u v := by
  simp only [wronskian, Polynomial.smul_eq_C_mul, map_add, map_mul, map_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

/-- Multiplicative scaling law for `Polynomial.wronskian`:
$W(g u, g v) = g^2 \, W(u, v)$. -/
theorem wronskian_mul_left (g u v : R[X]) :
    wronskian (g * u) (g * v) = g ^ 2 * wronskian u v := by
  simp only [wronskian, Polynomial.derivative_mul]; ring

/-- Characteristic-free Wronskian divisibility at a point $p \in R$: if $(X - p)^k \mid u$ and
$(X - p)^m \mid v$ with $1 \le k + m$, then $(X - p)^{k + m - 1} \mid W(u, v)$. -/
theorem pow_dvd_wronskian_of_pow_dvd {p : R} {k m : ℕ} {u v : R[X]}
    (hkm : 1 ≤ k + m) (hu : (X - C p) ^ k ∣ u) (hv : (X - C p) ^ m ∣ v) :
    (X - C p) ^ (k + m - 1) ∣ wronskian u v := by
  rw [wronskian]
  refine dvd_sub ?_ ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show k + 0 - 1 = k - 1 by omega]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (X - C p) (Nat.sub_le k 1)) hu) _
    · rw [show k + m - 1 = k + (m - 1) by omega, pow_add]
      exact mul_dvd_mul hu (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hv)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show 0 + m - 1 = m - 1 by omega]
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (X - C p) (Nat.sub_le m 1)) hv) _
    · rw [show k + m - 1 = (k - 1) + m by omega, pow_add]
      exact mul_dvd_mul (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hu) hv

private theorem degree_wronskian_le_of_degree_lt {n : ℕ} (hn : 2 ≤ n) {u v : R[X]}
    (hu : u.degree < (n : WithBot ℕ)) (hv : v.degree < ((n - 1 : ℕ) : WithBot ℕ)) :
    (wronskian u v).degree ≤ ((2 * (n - 2) : ℕ) : WithBot ℕ) := by
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hv0 : v = 0; · simp [hv0]
  have hu_nat : u.natDegree < n := by
    rw [Polynomial.degree_eq_natDegree hu0] at hu; exact WithBot.coe_lt_coe.mp hu
  have hv_nat : v.natDegree < n - 1 := by
    rw [Polynomial.degree_eq_natDegree hv0] at hv; exact WithBot.coe_lt_coe.mp hv
  have hu_le : u.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hu0]
    exact WithBot.coe_le_coe.mpr (show u.natDegree ≤ n - 1 by omega)
  have hv_le : v.degree ≤ ((n - 2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hv0]
    exact WithBot.coe_le_coe.mpr (show v.natDegree ≤ n - 2 by omega)
  have hsum : u.degree + v.degree ≤ ((2 * (n - 2) + 1 : ℕ) : WithBot ℕ) := by
    calc
      u.degree + v.degree
          ≤ ((n - 1 : ℕ) : WithBot ℕ) + ((n - 2 : ℕ) : WithBot ℕ) := add_le_add hu_le hv_le
      _ = (((n - 1) + (n - 2) : ℕ) : WithBot ℕ) := by norm_cast
      _ = ((2 * (n - 2) + 1 : ℕ) : WithBot ℕ) := by congr 1; omega
  have hlt := lt_of_lt_of_le (Polynomial.degree_wronskian_lt_add hu0 hv0) hsum
  by_cases hw : wronskian u v = 0
  · simp [hw]
  · rw [Polynomial.degree_eq_natDegree hw] at hlt ⊢
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))

private theorem split_top_coeff_degreeLT {n : ℕ} (hn : 1 ≤ n) (u : Polynomial.degreeLT R n) :
    ∃ u₀ : R[X], u₀.degree < ((n - 1 : ℕ) : WithBot ℕ) ∧
      (u : R[X]) = (u : R[X]).coeff (n - 1) • (X : R[X]) ^ (n - 1) + u₀ := by
  refine ⟨(u : R[X]) - (u : R[X]).coeff (n - 1) • (X : R[X]) ^ (n - 1), ?_, by abel⟩
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
  by_cases hkeq : k = n - 1
  · subst hkeq; simp
  · have hcoeff0 : (u : R[X]).coeff k = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero (u : R[X]) n).mp (Polynomial.mem_degreeLT.mp u.2) k
        (by omega)
    simp [hkeq, hcoeff0]

private theorem degree_C_mul_le_self (c : R) (f : R[X]) : (C c * f).degree ≤ f.degree :=
  (Polynomial.degree_mul_le (C c) f).trans
    ((add_le_add_left Polynomial.degree_C_le f.degree).trans (zero_add _).le)

/-- Leading-term cancellation degree bound for Wronskians on $R[X]_{< n}$ ($n \ge 2$):
for all $u, v \in R[X]_{< n}$, $\deg W(u, v) \le 2 (n - 2)$. -/
theorem degree_wronskian_le_of_mem_degreeLT {n : ℕ} (hn : 2 ≤ n)
    (u v : Polynomial.degreeLT R n) :
    (wronskian (u : R[X]) (v : R[X])).degree ≤ ((2 * (n - 2) : ℕ) : WithBot ℕ) := by
  obtain ⟨u₀, hu₀, hu_eq⟩ := split_top_coeff_degreeLT (by omega : 1 ≤ n) u
  obtain ⟨v₀, hv₀, hv_eq⟩ := split_top_coeff_degreeLT (by omega : 1 ≤ n) v
  set a : R := (u : R[X]).coeff (n - 1)
  set b : R := (v : R[X]).coeff (n - 1)
  set Xpow : R[X] := (X : R[X]) ^ (n - 1)
  have hXpow_deg : Xpow.degree < (n : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_X_pow_le (n - 1))
      (WithBot.coe_lt_coe.mpr (show n - 1 < n by omega))
  have hu₀_lt : u₀.degree < (n : WithBot ℕ) :=
    lt_of_lt_of_le hu₀ (WithBot.coe_le_coe.mpr (Nat.sub_le n 1))
  have hexpand : wronskian (u : R[X]) (v : R[X]) =
      C a * wronskian Xpow v₀ + C b * wronskian u₀ Xpow + wronskian u₀ v₀ := by
    rw [hu_eq, hv_eq]
    simp only [wronskian, Polynomial.smul_eq_C_mul, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    ring
  rw [hexpand]
  have h1 := (degree_C_mul_le_self a _).trans (degree_wronskian_le_of_degree_lt hn hXpow_deg hv₀)
  have h2 : (C b * wronskian u₀ Xpow).degree ≤ ((2 * (n - 2) : ℕ) : WithBot ℕ) := by
    rw [← Polynomial.wronskian_neg_eq Xpow u₀, mul_neg, Polynomial.degree_neg]
    exact (degree_C_mul_le_self b _).trans (degree_wronskian_le_of_degree_lt hn hXpow_deg hu₀)
  have h3 := degree_wronskian_le_of_degree_lt hn hu₀_lt hv₀
  exact (Polynomial.degree_add_le _ _).trans
    (max_le ((Polynomial.degree_add_le _ _).trans (max_le h1 h2)) h3)

/-- Natural-degree bound for Wronskians on $R[X]_{< n}$ ($n \ge 2$): either $W(u, v) = 0$ or
$\mathrm{natDegree}\,W(u, v) \le 2 (n - 2)$. -/
theorem natDegree_wronskian_le_of_mem_degreeLT {n : ℕ} (hn : 2 ≤ n)
    (u v : Polynomial.degreeLT R n) :
    wronskian (u : R[X]) (v : R[X]) = 0 ∨
      (wronskian (u : R[X]) (v : R[X])).natDegree ≤ 2 * (n - 2) := by
  by_cases hw : wronskian (u : R[X]) (v : R[X]) = 0
  · exact Or.inl hw
  · right
    have hdeg := degree_wronskian_le_of_mem_degreeLT hn u v
    rw [Polynomial.degree_eq_natDegree hw] at hdeg
    exact WithBot.coe_le_coe.mp hdeg

end WronskianAlgebra

section WronskianField

variable {K : Type*} [Field K]

private theorem exists_span_pair_of_finrank_eq_two {V : Type*} [AddCommGroup V] [Module K V]
    {Λ : Submodule K V} (hdim : Module.finrank K Λ = 2) {w₀ : V} (hw₀ : w₀ ∈ Λ) (hw₀_ne : w₀ ≠ 0) :
    ∃ w₁ ∈ Λ, ∀ u ∈ Λ, ∃ c₁ c₂ : K, u = c₁ • w₀ + c₂ • w₁ := by
  have : FiniteDimensional K Λ := FiniteDimensional.of_finrank_eq_succ hdim
  let v₀ : Λ := ⟨w₀, hw₀⟩
  have hL_dim : Module.finrank K (K ∙ v₀) = 1 :=
    finrank_span_singleton (fun h ↦ hw₀_ne (congrArg Subtype.val h))
  have hL_lt : (K ∙ v₀ : Submodule K Λ) < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ by rw [htop, finrank_top, hdim] at hL_dim; omega
  obtain ⟨v₁, -, hv₁_not⟩ := IsConcreteLE.exists_of_lt hL_lt
  have hspan_top : Submodule.span K ({v₀, v₁} : Set Λ) = ⊤ := by
    have hlt_span : (K ∙ v₀ : Submodule K Λ) < Submodule.span K ({v₀, v₁} : Set Λ) :=
      lt_of_le_of_ne (Submodule.span_mono (by simp)) fun heq ↦
        hv₁_not (heq ▸ Submodule.subset_span (by simp))
    have hfin_gt : 1 < Module.finrank K (Submodule.span K ({v₀, v₁} : Set Λ)) :=
      hL_dim ▸ Submodule.finrank_lt_finrank_of_lt hlt_span
    have hfin_le : Module.finrank K (Submodule.span K ({v₀, v₁} : Set Λ)) ≤ 2 :=
      (Submodule.finrank_le _).trans hdim.le
    exact Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨v₁.1, v₁.2, fun u hu ↦ ?_⟩
  have hmem : (⟨u, hu⟩ : Λ) ∈ Submodule.span K ({v₀, v₁} : Set Λ) := hspan_top ▸ trivial
  rcases Submodule.mem_span_pair.mp hmem with ⟨c₁, c₂, hcomb⟩
  exact ⟨c₁, c₂, (congrArg Subtype.val hcomb).symm⟩

/-- Every pair of polynomials $u, v$ in a $2$-plane $\Lambda \in \sigma_{a, b}(F_\bullet(p))$
satisfies $(X - p)^{a + b} \mid W(u, v)$. -/
theorem pow_dvd_wronskian_of_mem_osculatingSchubert {n a b : ℕ} {p : K}
    {Λ : Submodule K (Polynomial.degreeLT K n)}
    (hΛ : Λ ∈ Module.schubertCycle (osculatingFlag K n p) a b)
    {u v : Polynomial.degreeLT K n} (hu : u ∈ Λ) (hv : v ∈ Λ) :
    (X - C p) ^ (a + b) ∣ wronskian (u : K[X]) (v : K[X]) := by
  rcases hΛ with ⟨hdim, ⟨hba, han⟩, hle, hinf⟩
  obtain ⟨w₀, ⟨hw₀_Λ, hw₀_osc⟩, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨w₁, hw₁_Λ, hspan⟩ := exists_span_pair_of_finrank_eq_two hdim hw₀_Λ hw₀_ne
  obtain ⟨c₁, c₂, hu_eq⟩ := hspan u hu
  obtain ⟨d₁, d₂, hv_eq⟩ := hspan v hv
  have hw₀_dvd : (X - C p) ^ (a + 1) ∣ (w₀ : K[X]) := by
    have hexp : n - (n - 1 - a) = a + 1 := by omega
    simpa only [hexp] using mem_osculatingFlag_subspace_iff.mp hw₀_osc
  have hw₁_dvd : (X - C p) ^ b ∣ (w₁ : K[X]) := by
    have hexp : n - (n - b) = b := by omega
    simpa only [hexp] using mem_osculatingFlag_subspace_iff.mp (hle hw₁_Λ)
  have hW₀₁ : (X - C p) ^ (a + b) ∣ wronskian (w₀ : K[X]) (w₁ : K[X]) := by
    have hexp : (a + 1) + b - 1 = a + b := by omega
    simpa only [hexp] using
      pow_dvd_wronskian_of_pow_dvd (by omega : 1 ≤ (a + 1) + b) hw₀_dvd hw₁_dvd
  have hu_val : (u : K[X]) = c₁ • (w₀ : K[X]) + c₂ • (w₁ : K[X]) := by
    simpa using congrArg Subtype.val hu_eq
  have hv_val : (v : K[X]) = d₁ • (w₀ : K[X]) + d₂ • (w₁ : K[X]) := by
    simpa using congrArg Subtype.val hv_eq
  rw [hu_val, hv_val, wronskian_linear_comb]
  exact dvd_mul_of_dvd_right hW₀₁ _

/-- Over a field $K$ of characteristic zero, the Wronskian of two polynomials $u, v \in K[X]$ is
nonzero if and only if $u$ and $v$ are $K$-linearly independent. -/
theorem wronskian_ne_zero_iff_linearIndependent [CharZero K] {u v : K[X]} :
    wronskian u v ≠ 0 ↔ LinearIndependent K ![u, v] := by
  constructor
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hu_eq : u = (-(c 0)⁻¹ * c 1) • v := by
        have h1 : c 0 • u = (-c 1) • v := neg_smul (c 1) v ▸ eq_neg_of_add_eq_zero_left hcomb
        calc
          u = (c 0)⁻¹ • (c 0 • u) := (inv_smul_smul₀ h0 u).symm
          _ = (c 0)⁻¹ • ((-c 1) • v) := by rw [h1]
          _ = (-(c 0)⁻¹ * c 1) • v := by rw [smul_smul]; ring_nf
      apply hw
      rw [hu_eq, Polynomial.smul_eq_C_mul]
      have hW := wronskian_linear_comb (-(c 0)⁻¹ * c 1) 0 1 0 v v
      simp only [zero_smul, add_zero, one_smul, Polynomial.smul_eq_C_mul,
        Polynomial.wronskian_self_eq_zero, mul_zero] at hW
      exact hW
    have hc1 : c 1 = 0 := by
      by_contra h1
      rw [hc0, zero_smul, zero_add] at hcomb
      exact hw (by rw [(smul_eq_zero.mp hcomb).resolve_left h1, Polynomial.wronskian_zero_right])
    intro i; fin_cases i <;> assumption
  · intro hli hw
    have hu0 : u ≠ 0 := hli.ne_zero 0
    classical
    let g : K[X] := EuclideanDomain.gcd u v
    have hg0 : g ≠ 0 := fun h ↦ hu0 (by simpa [g, h] using EuclideanDomain.gcd_dvd_left u v)
    let u₁ : K[X] := u / g
    let v₁ : K[X] := v / g
    have hu_eq : g * u₁ = u :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left u v)
    have hv_eq : g * v₁ = v :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right u v)
    have hcop : IsCoprime u₁ v₁ := by
      refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, mul_left_cancel₀ hg0 ?_⟩
      calc
        g * (EuclideanDomain.gcdA u v * u₁ + EuclideanDomain.gcdB u v * v₁)
            = (g * u₁) * EuclideanDomain.gcdA u v + (g * v₁) * EuclideanDomain.gcdB u v := by ring
        _ = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v := by rw [hu_eq, hv_eq]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab u v).symm
        _ = g * 1 := (mul_one g).symm
    have hw₁ : wronskian u₁ v₁ = 0 :=
      (mul_eq_zero.mp (by rw [← wronskian_mul_left, hu_eq, hv_eq, hw])).resolve_left
        (pow_ne_zero 2 hg0)
    obtain ⟨hdu₁, hdv₁⟩ := hcop.wronskian_eq_zero_iff.mp hw₁
    have hu₁C : u₁ = C (u₁.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hdu₁
    have hv₁C : v₁ = C (v₁.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hdv₁
    set α : K := u₁.coeff 0
    set β : K := v₁.coeff 0
    have hα_ne : α ≠ 0 := fun h0 ↦ hu0 (by rw [← hu_eq, hu₁C, h0, map_zero, mul_zero])
    have hlin := Fintype.linearIndependent_iff.mp hli ![β, -α] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.smul_eq_C_mul, ← hu_eq, ← hv_eq]
      rw [hu₁C, hv₁C, map_neg]; ring)
    exact hα_ne (neg_eq_zero.mp (by simpa using hlin 1))

/-- Over a field $K$ of characteristic zero, any $K$-linearly independent pair of polynomials
$u, v \in K[X]$ has nonzero Wronskian $W(u, v) \neq 0$. -/
theorem wronskian_ne_zero_of_linearIndependent [CharZero K] {u v : K[X]}
    (hli : LinearIndependent K ![u, v]) :
    wronskian u v ≠ 0 :=
  wronskian_ne_zero_iff_linearIndependent.mpr hli

private theorem prod_pow_dvd_wronskian_of_mem_iInter {ι : Type*} [Fintype ι] {n : ℕ}
    {p : ι → K} (hp : Function.Injective p) {a b : ι → ℕ}
    {Λ : Submodule K (Polynomial.degreeLT K n)}
    (hΛ : Λ ∈ ⋂ i, Module.schubertCycle (osculatingFlag K n (p i)) (a i) (b i))
    {u v : Polynomial.degreeLT K n} (hu : u ∈ Λ) (hv : v ∈ Λ) :
    (∏ i, (X - C (p i)) ^ (a i + b i)) ∣ wronskian (u : K[X]) (v : K[X]) := by
  refine Fintype.prod_dvd_of_coprime (fun i j hij ↦ ?_) fun i ↦
    pow_dvd_wronskian_of_mem_osculatingSchubert (Set.mem_iInter.mp hΛ i) hu hv
  have hcop := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr (hp.ne hij)))
  exact (hcop.pow_left (m := a i + b i)).pow_right (n := a j + b j)

private theorem natDegree_prod_X_sub_C_pow {ι : Type*} [Fintype ι] (p : ι → K) (e : ι → ℕ) :
    (∏ i, (X - C (p i)) ^ (e i)).natDegree = ∑ i, e i := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (p i)).pow (e i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- **Eisenbud--Harris Osculating Schubert Emptiness Theorem**: over a characteristic-zero field
$K$, if $p : \iota \to K$ is injective on a finite index type $\iota$, $n \ge 2$, and
$\sum_{i \in \iota} (a_i + b_i) > 2 (n - 2)$, then the intersection of the osculating two-plane
Schubert cycles $\bigcap_{i \in \iota} \sigma_{a_i, b_i}(F_\bullet(p_i))$ is empty. -/
theorem osculatingSchubert_iInter_eq_empty_of_gt [CharZero K] {ι : Type*} [Fintype ι] {n : ℕ}
    {p : ι → K} (hp : Function.Injective p) {a b : ι → ℕ} (hn : 2 ≤ n)
    (hsum : 2 * (n - 2) < ∑ i, (a i + b i)) :
    (⋂ i, Module.schubertCycle (osculatingFlag K n (p i)) (a i) (b i)) = ∅ := by
  ext Λ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hΛ
  have hne_univ : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum
  obtain ⟨i₀, -⟩ := hne_univ
  have hdim : Module.finrank K Λ = 2 := (Set.mem_iInter.mp hΛ i₀).1
  have : FiniteDimensional K Λ := FiniteDimensional.of_finrank_eq_succ hdim
  let bas : Module.Basis (Fin 2) K Λ := Module.finBasisOfFinrankEq K Λ hdim
  let u : Polynomial.degreeLT K n := (bas 0).1
  let v : Polynomial.degreeLT K n := (bas 1).1
  have hli_sub : LinearIndependent K ![u, v] := by
    have hcomp := bas.linearIndependent.map' Λ.subtype Λ.ker_subtype
    have hfun : ![u, v] = fun j : Fin 2 ↦ (bas j : Polynomial.degreeLT K n) := by
      ext j; fin_cases j <;> rfl
    rwa [hfun]
  have hli : LinearIndependent K ![(u : K[X]), (v : K[X])] := by
    have hcomp :=
      hli_sub.map' (Polynomial.degreeLT K n).subtype (Polynomial.degreeLT K n).ker_subtype
    have hfun : ![(u : K[X]), (v : K[X])] = (Polynomial.degreeLT K n).subtype ∘ ![u, v] := by
      ext j; fin_cases j <;> rfl
    rwa [hfun]
  have hw_ne := wronskian_ne_zero_of_linearIndependent hli
  have hw_deg := (natDegree_wronskian_le_of_mem_degreeLT hn u v).resolve_left hw_ne
  have hdvd : (∏ i, (X - C (p i)) ^ (a i + b i)) ∣ wronskian (u : K[X]) (v : K[X]) :=
    prod_pow_dvd_wronskian_of_mem_iInter hp hΛ (bas 0).2 (bas 1).2
  have hle := Polynomial.natDegree_le_of_dvd hdvd hw_ne
  rw [natDegree_prod_X_sub_C_pow] at hle
  omega

/-- **Zero-Dimensional Wronskian Rigidity Theorem**: over a characteristic-zero field $K$, if
$p : \iota \to K$ is injective on a finite index type $\iota$, $n \ge 2$, and
$\sum_{i \in \iota} (a_i + b_i) = 2 (n - 2)$, then for any $2$-plane
$\Lambda \in \bigcap_{i \in \iota} \sigma_{a_i, b_i}(F_\bullet(p_i))$ and any $K$-linearly
independent pair $u, v \in \Lambda$, the Wronskian $W(u, v)$ is a nonzero scalar multiple of
$\prod_{i \in \iota} (X - p_i)^{a_i + b_i}$. -/
theorem exists_wronskian_eq_C_mul_prod_of_mem_osculatingSchubert [CharZero K] {ι : Type*}
    [Fintype ι] {n : ℕ} {p : ι → K} (hp : Function.Injective p) {a b : ι → ℕ} (hn : 2 ≤ n)
    (hsum : ∑ i, (a i + b i) = 2 * (n - 2))
    {Λ : Submodule K (Polynomial.degreeLT K n)}
    (hΛ : Λ ∈ ⋂ i, Module.schubertCycle (osculatingFlag K n (p i)) (a i) (b i))
    {u v : Polynomial.degreeLT K n} (hu : u ∈ Λ) (hv : v ∈ Λ)
    (hli : LinearIndependent K ![(u : K[X]), (v : K[X])]) :
    ∃ c : K, c ≠ 0 ∧
      wronskian (u : K[X]) (v : K[X]) =
        C c * ∏ i, (X - C (p i)) ^ (a i + b i) := by
  have hw_ne := wronskian_ne_zero_of_linearIndependent hli
  have hw_deg := (natDegree_wronskian_le_of_mem_degreeLT hn u v).resolve_left hw_ne
  obtain ⟨q, hq⟩ := prod_pow_dvd_wronskian_of_mem_iInter hp hΛ hu hv
  have hP_ne : (∏ i, (X - C (p i)) ^ (a i + b i)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦
      (Polynomial.monic_X_sub_C (p i)).pow (a i + b i)).ne_zero
  have hq_ne : q ≠ 0 := fun h0 ↦ hw_ne (by rw [hq, h0, mul_zero])
  have hdeg_mul : (wronskian (u : K[X]) (v : K[X])).natDegree =
      (∑ i, (a i + b i)) + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hP_ne hq_ne, natDegree_prod_X_sub_C_pow]
  set c : K := q.coeff 0
  have hqC : q = C c := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  exact ⟨c, fun h0 ↦ hq_ne (by rw [hqC, h0, map_zero]), by rw [hq, hqC, mul_comm]⟩

end WronskianField

/-! ### Domain-authentic non-vacuity and non-membership witnesses over $\mathbb{Q}$ -/

section Witnesses

/-- Positive non-vacuity witness over $\mathbb{Q}$: in $\mathbb{Q}[X]_{< 4}$, the $2$-plane
$\Lambda = \mathrm{span}_{\mathbb{Q}}\{X, X^2\}$ lies in the osculating Schubert cycle
$\sigma_{1, 1}(F_\bullet(0))$. -/
theorem exists_mem_osculatingSchubert_rat_four :
    ∃ Λ : Submodule ℚ (Polynomial.degreeLT ℚ 4),
      Λ ∈ Module.schubertCycle (osculatingFlag ℚ 4 0) 1 1 := by
  let u : Polynomial.degreeLT ℚ 4 := ⟨X, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)⟩
  let v : Polynomial.degreeLT ℚ 4 := ⟨X ^ 2, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide)⟩
  let Λ : Submodule ℚ (Polynomial.degreeLT ℚ 4) := Submodule.span ℚ (Set.range ![u, v])
  have hli : LinearIndependent ℚ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • (X : ℚ[X]) + c 1 • (X ^ 2 : ℚ[X]) = 0 := by
      simpa [Fin.sum_univ_two, u, v] using congrArg Subtype.val hc
    have h1 : c 0 = 0 := by
      simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using
        congrArg (fun f : ℚ[X] ↦ f.coeff 1) hval
    have h2 : c 1 = 0 := by
      simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using
        congrArg (fun f : ℚ[X] ↦ f.coeff 2) hval
    intro i; fin_cases i <;> assumption
  refine ⟨Λ, by simpa [Λ] using finrank_span_eq_card hli, ⟨le_refl 1, by decide⟩, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_osculatingFlag_subspace_iff]
    fin_cases i
    · simp [u]
    · simp [v, pow_two]
  · intro hbot
    have hv_mem : v ∈ Λ ⊓ (osculatingFlag ℚ 4 0).subspace ⟨4 - 1 - 1, by omega⟩ := by
      refine ⟨Submodule.subset_span ⟨1, rfl⟩, ?_⟩
      change v ∈ (osculatingFlag ℚ 4 0).subspace ⟨4 - 1 - 1, by omega⟩
      rw [mem_osculatingFlag_subspace_iff]; simp [v]
    rw [hbot, Submodule.mem_bot] at hv_mem
    have h2 := congrArg (fun f : Polynomial.degreeLT ℚ 4 ↦ (f : ℚ[X]).coeff 2) hv_mem
    simp [v] at h2

/-- Negative non-membership witness over $\mathbb{Q}$: in $\mathbb{Q}[X]_{< 4}$, the $2$-plane
$\Lambda = \mathrm{span}_{\mathbb{Q}}\{1, X\}$ has dimension $2$ yet does not lie in
$\sigma_{1, 1}(F_\bullet(0))$. -/
theorem exists_not_mem_osculatingSchubert_rat_four :
    ∃ Λ : Submodule ℚ (Polynomial.degreeLT ℚ 4),
      Module.finrank ℚ Λ = 2 ∧
        Λ ∉ Module.schubertCycle (osculatingFlag ℚ 4 0) 1 1 := by
  let u : Polynomial.degreeLT ℚ 4 := ⟨1, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)⟩
  let v : Polynomial.degreeLT ℚ 4 := ⟨X, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)⟩
  let Λ : Submodule ℚ (Polynomial.degreeLT ℚ 4) := Submodule.span ℚ (Set.range ![u, v])
  have hli : LinearIndependent ℚ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • (1 : ℚ[X]) + c 1 • (X : ℚ[X]) = 0 := by
      simpa [Fin.sum_univ_two, u, v] using congrArg Subtype.val hc
    have h0 : c 0 = 0 := by
      simpa [Polynomial.coeff_one, Polynomial.coeff_X] using
        congrArg (fun f : ℚ[X] ↦ f.coeff 0) hval
    have h1 : c 1 = 0 := by
      simpa [Polynomial.coeff_one, Polynomial.coeff_X] using
        congrArg (fun f : ℚ[X] ↦ f.coeff 1) hval
    intro i; fin_cases i <;> assumption
  refine ⟨Λ, by simpa [Λ] using finrank_span_eq_card hli, fun hmem ↦ ?_⟩
  rcases hmem with ⟨_, ⟨_, _⟩, hle, _⟩
  have hu_osc := mem_osculatingFlag_subspace_iff.mp (hle (Submodule.subset_span ⟨0, rfl⟩))
  simp only [map_zero, sub_zero, show 4 - (4 - 1) = 1 from rfl, pow_one, u] at hu_osc
  rcases hu_osc with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval (0 : ℚ)) hq
  simp at hev

end Witnesses

end Polynomial
