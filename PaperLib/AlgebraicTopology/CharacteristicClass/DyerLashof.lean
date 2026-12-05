module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Dual Steenrod Homology, Steinberger's Inverse Series, Dyer–Lashof Operations, and Thom Orientation

As an $\mathcal{E}_\infty$-ring spectrum, $H\mathbb{F}_2$ endows $\mathcal{A}_* =
\mathbb{F}_2[\xi_1, \xi_2, \dots]$ with Dyer–Lashof operations governed by Steinberger's inverse
power series, while the Thom orientation sends positive-degree cobordism classes to decomposables.

## Main declarations

- `AlgebraicTopology.DyerLashofOps`, `AlgebraicTopology.mvPolyTotalQ`,
  `AlgebraicTopology.mvPolyDyerLashof`, `AlgebraicTopology.DyerLashofOps.ofMvPolynomial`
- `AlgebraicTopology.SteenrodHomology`, `AlgebraicTopology.SteenrodHomology.xi`,
  `AlgebraicTopology.SteenrodHomology.xiBar`, `AlgebraicTopology.SteenrodHomology.steinbergerCoeff`,
  `AlgebraicTopology.SteenrodHomology.steinbergerSeries`,
  `AlgebraicTopology.SteenrodHomology.xiTotalSeries`,
  `AlgebraicTopology.SteenrodHomology.steinbergerSeries_mul_xiTotalSeries`
- `AlgebraicTopology.SteenrodHomology.IsDyerLashofSeries`,
  `AlgebraicTopology.SteenrodHomology.steenrodConjSeries`,
  `AlgebraicTopology.SteenrodHomology.steenrodGenSeries`,
  `AlgebraicTopology.SteenrodHomology.steenrodGenQ`,
  `AlgebraicTopology.SteenrodHomology.dyerLashof_xiBar`,
  `AlgebraicTopology.SteenrodHomology.dyerLashof_two_pow_xiBar`
- `AlgebraicTopology.SteenrodHomology.augmentationIdeal`,
  `AlgebraicTopology.SteenrodHomology.decomposableIdeal`,
  `AlgebraicTopology.SteenrodHomology.thomOrientationHom`,
  `AlgebraicTopology.SteenrodHomology.constantCoeff_pderiv_eq_zero_of_mem_decomposableIdeal`,
  `AlgebraicTopology.SteenrodHomology.xi_not_mem_decomposableIdeal`
-/

@[expose] public section

namespace AlgebraicTopology

section CharTwoHelpers

variable {R : Type*} [CommSemiring R] [CharP R 2]
private lemma sum_range_two_mul_add_one_symm (g : ℕ → R) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1 + 1), g r * g (2 * m + 1 - r) = 0 := by
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hrefl : (∑ k ∈ Finset.range (m + 1), g (m + 1 + k) * g (2 * m + 1 - (m + 1 + k))) =
      ∑ r ∈ Finset.range (m + 1), g r * g (2 * m + 1 - r) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [show m + 1 + (m + 1 - 1 - r) = 2 * m + 1 - r by omega,
      show 2 * m + 1 - (2 * m + 1 - r) = r by omega, mul_comm]
  rw [hrefl, CharTwo.add_self_eq_zero]

private lemma sum_range_two_mul_symm (g : ℕ → R) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), g r * g (2 * m - r) = g m ^ 2 := by
  rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hrefl : (∑ k ∈ Finset.range m, g (m + 1 + k) * g (2 * m - (m + 1 + k))) =
      ∑ r ∈ Finset.range m, g r * g (2 * m - r) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [show m + 1 + (m - 1 - r) = 2 * m - r by omega,
      show 2 * m - (2 * m - r) = r by omega, mul_comm]
  rw [hrefl, show 2 * m - m = m by omega, ← sq]
  rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

private lemma coeff_two_mul_sq_charTwo (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (2 * m) (f ^ 2) = PowerSeries.coeff m f ^ 2 := by
  rw [sq f, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_range_two_mul_symm (fun r ↦ PowerSeries.coeff r f) m

private lemma coeff_two_mul_add_one_sq_charTwo (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (f ^ 2) = 0 := by
  rw [sq f, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_range_two_mul_add_one_symm (fun r ↦ PowerSeries.coeff r f) m

end CharTwoHelpers

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  have h : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by ext k; simp; omega
  rw [h, Finset.sum_insert (by simp)]

/-! ### Dyer–Lashof operation families and polynomial extensions -/
/-- Additive Dyer–Lashof operations $Q^s \colon A \to A$ satisfying unit and Cartan laws. -/
class DyerLashofOps (A : Type*) [CommSemiring A] where
  /-- The $s$-th Dyer–Lashof additive operation $Q^s \colon A \to+ A$. -/
  dyerLashof (s : ℕ) : A →+ A
  /-- Unit normalization in degree $0$: $Q^0(1) = 1$. -/
  dyerLashof_zero_one : dyerLashof 0 1 = 1
  /-- Unit vanishing in positive degrees: $Q^s(1) = 0$ for $s \ge 1$. -/
  dyerLashof_pos_one : ∀ {s : ℕ}, 1 ≤ s → dyerLashof s 1 = 0
  /-- The Cartan formula $Q^s(xy) = \sum_{r=0}^s (Q^r x)(Q^{s-r} y)$. -/
  dyerLashof_mul (s : ℕ) (x y : A) :
    dyerLashof s (x * y) = ∑ r ∈ Finset.range (s + 1), dyerLashof r x * dyerLashof (s - r) y

namespace DyerLashofOps

section CommSemiring

variable {A : Type*} [CommSemiring A] [DyerLashofOps A]
attribute [simp, grind =] dyerLashof_zero_one
/-- Action of $Q^s$ on $1$: equal to $1$ for $s = 0$ and $0$ otherwise. -/
lemma dyerLashof_one (s : ℕ) : dyerLashof s (1 : A) = if s = 0 then 1 else 0 := by
  rcases s with _ | m <;> simp [dyerLashof_pos_one]

/-- Total Dyer–Lashof ring map $\mathcal{Q}(x) = \sum_{s \ge 0} (Q^s x) t^s \in A[\![t]\!]$. -/
noncomputable def totalSeries : A →+* PowerSeries A where
  toFun x := PowerSeries.mk fun s ↦ dyerLashof s x
  map_one' := by ext s; rw [PowerSeries.coeff_mk, dyerLashof_one, PowerSeries.coeff_one]
  map_mul' x y := by
    ext s; simp [dyerLashof_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  map_zero' := by ext s; simp
  map_add' x y := by ext s; simp

/-- Definitional expansion of `DyerLashofOps.totalSeries`. -/
lemma totalSeries_def (x : A) : totalSeries x = PowerSeries.mk fun s ↦ dyerLashof s x := rfl

/-- Coefficient extraction $[t^s]\mathcal{Q}(x) = Q^s(x)$ for `totalSeries`. -/
@[simp, grind =] lemma coeff_totalSeries (s : ℕ) (x : A) :
    PowerSeries.coeff s (totalSeries x) = dyerLashof s x :=
  PowerSeries.coeff_mk s (fun s ↦ dyerLashof s x)

/-- Total Dyer–Lashof $\mathbb{F}_2$-algebra map $\mathcal{Q} \colon A \to A[\![t]\!]$. -/
noncomputable def totalAlgHom [Algebra (ZMod 2) A] : A →ₐ[ZMod 2] PowerSeries A where
  toRingHom := totalSeries
  commutes' r := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp

/-- Definitional expansion of `DyerLashofOps.totalAlgHom`. -/
lemma totalAlgHom_def [Algebra (ZMod 2) A] (x : A) : totalAlgHom x = totalSeries x := rfl

/-- Coefficient extraction $[t^s]\mathcal{Q}(x) = Q^s(x)$ for `totalAlgHom`. -/
@[simp, grind =] lemma coeff_totalAlgHom [Algebra (ZMod 2) A] (s : ℕ) (x : A) :
    PowerSeries.coeff s (totalAlgHom x) = dyerLashof s x :=
  PowerSeries.coeff_mk s (fun s ↦ dyerLashof s x)

/-- Any $Q^r$-invariant ideal $J \triangleleft A$ has $Q^s$-invariant square $J^2$. -/
theorem dyerLashof_mem_sq_of_mapsTo {J : Ideal A}
    (hJ : ∀ r, ∀ x ∈ J, dyerLashof r x ∈ J) (s : ℕ) {f : A} (hf : f ∈ J ^ 2) :
    dyerLashof s f ∈ J ^ 2 := by
  rw [sq] at hf ⊢; refine Submodule.smul_induction_on hf (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ ?_)
  · rw [smul_eq_mul, dyerLashof_mul]
    exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_mul (hJ r x hx) (hJ (s - r) y hy)
  · rw [map_add]; exact Ideal.add_mem _ hx hy

end CommSemiring

section OfTotalSeries

variable {A : Type*} [CommSemiring A]
/-- `DyerLashofOps` induced on $A$ by any ring map $\mathcal{Q} \colon A \to A[\![t]\!]$. -/
@[instance_reducible]
noncomputable def ofTotalSeries (Q : A →+* PowerSeries A) : DyerLashofOps A where
  dyerLashof s := (PowerSeries.coeff s).toAddMonoidHom.comp Q.toAddMonoidHom
  dyerLashof_zero_one := by simp
  dyerLashof_pos_one {s} hs := by simp [PowerSeries.coeff_one, show s ≠ 0 by omega]
  dyerLashof_mul s x y := by
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, RingHom.toAddMonoidHom_eq_coe,
      Function.comp_apply, AddMonoidHom.coe_ofClass, map_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Action of the $s$-th Dyer–Lashof operation induced by a total series $Q$. -/
lemma dyerLashof_ofTotalSeries (Q : A →+* PowerSeries A) (s : ℕ) (x : A) :
    (ofTotalSeries Q).dyerLashof s x = PowerSeries.coeff s (Q x) := rfl

end OfTotalSeries

section CharTwo

variable {A : Type*} [CommSemiring A] [CharP A 2] [DyerLashofOps A]
/-- Even Frobenius squaring in characteristic $2$: $Q^{2m}(x^2) = (Q^m x)^2$. -/
theorem dyerLashof_two_mul_sq (m : ℕ) (x : A) :
    dyerLashof (2 * m) (x ^ 2) = dyerLashof m x ^ 2 := by
  rw [sq x, dyerLashof_mul]; exact sum_range_two_mul_symm (fun r ↦ dyerLashof r x) m

/-- Odd Dyer–Lashof operations vanish on squares in characteristic $2$: $Q^{2m + 1}(x^2) = 0$. -/
@[simp, grind =] theorem dyerLashof_two_mul_add_one_sq (m : ℕ) (x : A) :
    dyerLashof (2 * m + 1) (x ^ 2) = 0 := by
  rw [sq x, dyerLashof_mul]; exact sum_range_two_mul_add_one_symm (fun r ↦ dyerLashof r x) m

/-- Iterated Frobenius squaring in characteristic $2$: $Q^{2^k m}(x^{2^k}) = (Q^m x)^{2^k}$. -/
theorem dyerLashof_two_pow_mul_pow (k m : ℕ) (x : A) :
    dyerLashof (2 ^ k * m) (x ^ (2 ^ k)) = dyerLashof m x ^ (2 ^ k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring, show 2 ^ (k + 1) = 2 ^ k * 2 by ring,
      pow_mul x, pow_mul (dyerLashof m x), dyerLashof_two_mul_sq, ih]

end CharTwo

end DyerLashofOps

section MvPolynomialExtension

variable {σ : Type*}
/-- Total Dyer–Lashof $\mathbb{F}_2$-algebra map sending $X_k \mapsto \sum_s q(s, k) t^s$. -/
noncomputable def mvPolyTotalQ (q : ℕ → σ → MvPolynomial σ (ZMod 2)) :
    MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] PowerSeries (MvPolynomial σ (ZMod 2)) :=
  MvPolynomial.aeval fun k ↦ PowerSeries.mk fun s ↦ q s k

/-- Definitional expansion of `mvPolyTotalQ`. -/
lemma mvPolyTotalQ_def (q : ℕ → σ → MvPolynomial σ (ZMod 2)) :
    mvPolyTotalQ q = MvPolynomial.aeval fun k ↦ PowerSeries.mk fun s ↦ q s k := rfl

/-- Action of `mvPolyTotalQ q` on a polynomial generator $X_k$. -/
@[simp, grind =] lemma mvPolyTotalQ_X (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (k : σ) :
    mvPolyTotalQ q (MvPolynomial.X k) = PowerSeries.mk fun s ↦ q s k := MvPolynomial.aeval_X _ k

/-- Action of `mvPolyTotalQ q` on a scalar constant $a \in \mathbb{F}_2$. -/
@[grind =] lemma mvPolyTotalQ_C (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (a : ZMod 2) :
    mvPolyTotalQ q (MvPolynomial.C a) = PowerSeries.C (MvPolynomial.C a) := by
  rw [mvPolyTotalQ_def, MvPolynomial.aeval_C]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> simp

/-- Uniqueness of $\mathcal{Q}$ on $\mathbb{F}_2[X_k]$ from $X_k \mapsto \sum_s q(s,k)t^s$. -/
theorem eq_mvPolyTotalQ_of_X {q : ℕ → σ → MvPolynomial σ (ZMod 2)}
    {Φ : MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] PowerSeries (MvPolynomial σ (ZMod 2))}
    (hX : ∀ k : σ, Φ (MvPolynomial.X k) = PowerSeries.mk fun s ↦ q s k) :
    Φ = mvPolyTotalQ q := MvPolynomial.algHom_ext fun k ↦ (hX k).trans (mvPolyTotalQ_X q k).symm

/-- The $s$-th Dyer–Lashof additive map $[t^s]\mathcal{Q}$ on $\mathbb{F}_2[X_k]_{k \in \sigma}$. -/
noncomputable def mvPolyDyerLashof (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ) :
    MvPolynomial σ (ZMod 2) →+ MvPolynomial σ (ZMod 2) :=
  (PowerSeries.coeff s).toAddMonoidHom.comp (mvPolyTotalQ q).toRingHom.toAddMonoidHom

/-- Definitional expansion of `mvPolyDyerLashof`. -/
lemma mvPolyDyerLashof_def (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ) : mvPolyDyerLashof q s =
      (PowerSeries.coeff s).toAddMonoidHom.comp (mvPolyTotalQ q).toRingHom.toAddMonoidHom := rfl

/-- Evaluation of `mvPolyDyerLashof q s` as the $s$-th coefficient of `mvPolyTotalQ q`. -/
lemma mvPolyDyerLashof_apply (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ)
    (p : MvPolynomial σ (ZMod 2)) :
    mvPolyDyerLashof q s p = PowerSeries.coeff s (mvPolyTotalQ q p) := rfl

/-- Action of `mvPolyDyerLashof q s` on a polynomial generator $X_k$. -/
@[simp, grind =] lemma mvPolyDyerLashof_X (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ) (k : σ) :
    mvPolyDyerLashof q s (MvPolynomial.X k) = q s k := by
  rw [mvPolyDyerLashof_apply, mvPolyTotalQ_X, PowerSeries.coeff_mk]

/-- Action of `mvPolyDyerLashof q s` on a scalar constant $a \in \mathbb{F}_2$. -/
@[simp, grind =]
lemma mvPolyDyerLashof_C (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ) (a : ZMod 2) :
    mvPolyDyerLashof q s (MvPolynomial.C a) = if s = 0 then MvPolynomial.C a else 0 := by
  rw [mvPolyDyerLashof_apply, mvPolyTotalQ_C, PowerSeries.coeff_C]

/-- Canonical `DyerLashofOps` on $\mathbb{F}_2[X_k]_{k \in \sigma}$ from generator series $q$. -/
@[instance_reducible]
noncomputable def DyerLashofOps.ofMvPolynomial (q : ℕ → σ → MvPolynomial σ (ZMod 2)) :
    DyerLashofOps (MvPolynomial σ (ZMod 2)) :=
  DyerLashofOps.ofTotalSeries (mvPolyTotalQ q).toRingHom

/-- Evaluation of `(DyerLashofOps.ofMvPolynomial q).dyerLashof` via `mvPolyDyerLashof`. -/
lemma DyerLashofOps.dyerLashof_ofMvPolynomial (q : ℕ → σ → MvPolynomial σ (ZMod 2)) (s : ℕ)
    (p : MvPolynomial σ (ZMod 2)) :
    (DyerLashofOps.ofMvPolynomial q).dyerLashof s p = mvPolyDyerLashof q s p := rfl

end MvPolynomialExtension

/-! ### Dual Steenrod homology, Milnor conjugates, and Steinberger's inverse series -/
/-- Dual Steenrod algebra $\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$. -/
abbrev SteenrodHomology : Type := MvPolynomial ℕ (ZMod 2)

namespace SteenrodHomology

open scoped CharTwo
/-- Topological weight $w_{\mathcal{A}}(k) = 2^{k+1} - 1$ of $X_k = \xi_{k+1}$. -/
def steenrodWeight (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

/-- Definitional expansion of `steenrodWeight`. -/
lemma steenrodWeight_def (k : ℕ) : steenrodWeight k = 2 ^ (k + 1) - 1 := rfl

/-- The weight of $X_0 = \xi_1$ is $1$. -/
@[simp, grind =] lemma steenrodWeight_zero : steenrodWeight 0 = 1 := rfl

/-- Every topological weight `steenrodWeight k` is strictly positive. -/
@[simp] lemma steenrodWeight_pos (k : ℕ) : 0 < steenrodWeight k := by
  have h : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
  rw [steenrodWeight_def]; omega

/-- Milnor polynomial generators $\xi_k \in \mathcal{A}_*$ ($\xi_0 = 1$, $\xi_{k+1} = X_k$). -/
noncomputable def xi : ℕ → SteenrodHomology
  | 0 => 1
  | k + 1 => MvPolynomial.X k

/-- Degree-$0$ normalization $\xi_0 = 1$. -/
@[simp, grind =] lemma xi_zero : xi 0 = 1 := rfl

/-- Identification of positive Milnor generators $\xi_{k+1} = X_k$. -/
lemma xi_succ (k : ℕ) : xi (k + 1) = MvPolynomial.X k := rfl

/-- Each Milnor generator $\xi_k \in \mathcal{A}_*$ is weighted homogeneous of degree $2^k - 1$. -/
theorem isWeightedHomogeneous_xi (k : ℕ) :
    (xi k).IsWeightedHomogeneous steenrodWeight (2 ^ k - 1) := by
  cases k with
  | zero => exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) steenrodWeight
  | succ k => exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) steenrodWeight k

/-- Milnor conjugates $\overline{\xi}_i = \sum_{k=1}^i \overline{\xi}_{i-k}^{2^k} \xi_k$. -/
noncomputable def xiBar : ℕ → SteenrodHomology
  | 0 => 1
  | i + 1 =>
      (Finset.Icc 1 (i + 1)).attach.sum fun ⟨k, _⟩ ↦ xiBar (i + 1 - k) ^ (2 ^ k) * xi k
decreasing_by
  rename_i hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1; omega

/-- Degree-$0$ normalization $\overline{\xi}_0 = 1$. -/
@[simp, grind =] lemma xiBar_zero : xiBar 0 = 1 := by rw [xiBar]

/-- Recurrence expansion of $\overline{\xi}_{i+1}$ over $k \in \{1, \dots, i + 1\}$. -/
lemma xiBar_succ (i : ℕ) :
    xiBar (i + 1) = ∑ k ∈ Finset.Icc 1 (i + 1), xiBar (i + 1 - k) ^ (2 ^ k) * xi k := by
  conv_lhs => rw [xiBar]
  rw [Finset.sum_attach (Finset.Icc 1 (i + 1)) (fun k ↦ xiBar (i + 1 - k) ^ (2 ^ k) * xi k)]

/-- Recurrence expansion of $\overline{\xi}_i$ for any $i \ge 1$. -/
lemma xiBar_of_pos {i : ℕ} (hi : 1 ≤ i) :
    xiBar i = ∑ k ∈ Finset.Icc 1 i, xiBar (i - k) ^ (2 ^ k) * xi k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact xiBar_succ j

/-- Milnor's conjugate identity $\sum_{k=0}^i \overline{\xi}_{i-k}^{2^k} \xi_k = 0$ ($i \ge 1$). -/
theorem sum_xiBar_pow_mul_xi_eq_zero {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range (i + 1), xiBar (i - k) ^ (2 ^ k) * xi k = 0 := by
  rw [sum_range_succ_eq_zero_add_Icc, ← xiBar_of_pos hi]; simp [CharTwo.add_self_eq_zero]

/-- Splitting off the leading term $\xi_{i+1}$ from $\overline{\xi}_{i+1}$. -/
lemma xiBar_succ_eq_xi_add_sum (i : ℕ) :
    xiBar (i + 1) = xi (i + 1) + ∑ k ∈ Finset.Icc 1 i, xiBar (i + 1 - k) ^ (2 ^ k) * xi k := by
  rw [xiBar_succ, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.sum_insert (by simp)]
  simp

/-- Expressing $\xi_{i+1}$ as $\overline{\xi}_{i+1}$ plus lower-index conjugate products. -/
lemma xi_succ_eq_xiBar_add_sum (i : ℕ) :
    xi (i + 1) = xiBar (i + 1) + ∑ k ∈ Finset.Icc 1 i, xiBar (i + 1 - k) ^ (2 ^ k) * xi k := by
  rw [xiBar_succ_eq_xi_add_sum, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- In degree $1$, $\overline{\xi}_1 = \xi_1$. -/
theorem xiBar_one : xiBar 1 = xi 1 := by
  rw [xiBar_succ, Finset.Icc_self, Finset.sum_singleton]; simp

/-- In degree $3$, $\overline{\xi}_2 = \xi_2 + \xi_1^3$. -/
theorem xiBar_two : xiBar 2 = xi 2 + xi 1 ^ 3 := by
  rw [xiBar_succ, show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide), xiBar_one,
    xiBar_zero]
  simp only [Nat.reducePow, one_pow, one_mul]; ring

/-- Each Milnor conjugate $\overline{\xi}_i$ is weighted homogeneous of degree $2^i - 1$. -/
theorem isWeightedHomogeneous_xiBar (i : ℕ) :
    (xiBar i).IsWeightedHomogeneous steenrodWeight (2 ^ i - 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [xiBar_zero]; exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) steenrodWeight
    | succ i =>
      rw [xiBar_succ]; refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have h1 : 2 ^ k ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) hk.2
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ k * 2 ^ (i + 1 - k) = 2 ^ (i + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hk.2]
      convert ((ih (i + 1 - k) (by omega)).pow (2 ^ k)).mul (isWeightedHomogeneous_xi k) using 1
      rw [smul_eq_mul, Nat.mul_sub_one, hpow]; omega

/-- Steinberger inverse series coefficients $a_d \in \mathcal{A}_*$ ($a_0 = 1$). -/
noncomputable def steinbergerCoeff : ℕ → SteenrodHomology
  | 0 => 1
  | d + 1 =>
      (Finset.Icc 1 (d + 1)).attach.sum fun ⟨k, _⟩ ↦
        steinbergerCoeff (d + 1 - (2 ^ k - 1)) * (if 2 ^ k - 1 ≤ d + 1 then xi k else 0)
decreasing_by
  rename_i hk
  have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.1 hk).1; omega

/-- Degree-$0$ normalization $a_0 = 1$ of Steinberger's coefficients. -/
@[simp, grind =] lemma steinbergerCoeff_zero : steinbergerCoeff 0 = 1 := by rw [steinbergerCoeff]

/-- Recurrence formula for $a_d$ at any positive index $d \ge 1$. -/
lemma steinbergerCoeff_of_pos {d : ℕ} (hd : 1 ≤ d) : steinbergerCoeff d =
      ∑ k ∈ Finset.Icc 1 d,
        if 2 ^ k - 1 ≤ d then steinbergerCoeff (d - (2 ^ k - 1)) * xi k else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; conv_lhs => rw [steinbergerCoeff]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun k ↦ steinbergerCoeff (m + 1 - (2 ^ k - 1)) * (if 2 ^ k - 1 ≤ m + 1 then xi k else 0))]
  refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Degree-$1$ evaluation $a_1 = \xi_1$. -/
lemma steinbergerCoeff_one : steinbergerCoeff 1 = xi 1 := by
  rw [steinbergerCoeff_of_pos (le_refl 1), Finset.Icc_self, Finset.sum_singleton]; simp

/-- Recurrence $\sum_{k=0}^d [2^k - 1 \le d]\, a_{d - (2^k - 1)} \xi_k = 0$ ($d \ge 1$). -/
theorem sum_steinbergerCoeff_mul_xi_eq_zero {d : ℕ} (hd : 1 ≤ d) : ∑ k ∈ Finset.range (d + 1),
      (if 2 ^ k - 1 ≤ d then steinbergerCoeff (d - (2 ^ k - 1)) * xi k else 0) = 0 := by
  rw [sum_range_succ_eq_zero_add_Icc, ← steinbergerCoeff_of_pos hd]; simp [CharTwo.add_self_eq_zero]

/-- Each Steinberger coefficient $a_d \in \mathcal{A}_*$ is weighted homogeneous of degree $d$. -/
theorem isWeightedHomogeneous_steinbergerCoeff (d : ℕ) :
    (steinbergerCoeff d).IsWeightedHomogeneous steenrodWeight d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => rw [steinbergerCoeff_zero]; exact MvPolynomial.isWeightedHomogeneous_one _ _
    | succ m =>
      rw [steinbergerCoeff_of_pos (by omega)]
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; split_ifs with hle
      · have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk.1
        convert (ih (m + 1 - (2 ^ k - 1)) (by omega)).mul (isWeightedHomogeneous_xi k) using 1
        omega
      · exact MvPolynomial.isWeightedHomogeneous_zero (ZMod 2) steenrodWeight (m + 1)

/-- Steinberger's formal power series $A(t) = \sum_{d \ge 0} a_d t^d \in \mathcal{A}_*[\![t]\!]$. -/
noncomputable def steinbergerSeries : PowerSeries SteenrodHomology :=
  PowerSeries.mk steinbergerCoeff

/-- Definitional expansion of `steinbergerSeries`. -/
lemma steinbergerSeries_def : steinbergerSeries = PowerSeries.mk steinbergerCoeff := rfl

/-- The $d$-th coefficient of `steinbergerSeries` is `steinbergerCoeff d`. -/
@[simp, grind =] lemma coeff_steinbergerSeries (d : ℕ) :
    PowerSeries.coeff d steinbergerSeries = steinbergerCoeff d :=
  PowerSeries.coeff_mk d steinbergerCoeff

/-- Milnor generator power series $\Xi(t) = \sum_{k \ge 0} \xi_k t^{2^k - 1}$. -/
noncomputable def xiTotalSeries : PowerSeries SteenrodHomology :=
  PowerSeries.mk fun q ↦ ∑ k ∈ Finset.range (q + 1), if 2 ^ k - 1 = q then xi k else 0

/-- Definitional expansion of `xiTotalSeries`. -/
lemma xiTotalSeries_def : xiTotalSeries =
      PowerSeries.mk fun q ↦ ∑ k ∈ Finset.range (q + 1), if 2 ^ k - 1 = q then xi k else 0 := rfl

/-- Truncating the index sum for $[t^q]\Xi(t)$ at any $d \ge q$. -/
lemma coeff_xiTotalSeries_eq_sum_range {q d : ℕ} (hqd : q ≤ d) : PowerSeries.coeff q xiTotalSeries =
      ∑ k ∈ Finset.range (d + 1), if 2 ^ k - 1 = q then xi k else 0 := by
  rw [xiTotalSeries, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkq ↦ ?_
  rw [Finset.mem_range, not_lt] at hkq; have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  simp [show 2 ^ k - 1 ≠ q by omega]

/-- Degree-$d$ coefficient of the product $A(t) \cdot \Xi(t)$. -/
lemma coeff_steinbergerSeries_mul_xiTotalSeries (d : ℕ) :
    PowerSeries.coeff d (steinbergerSeries * xiTotalSeries) =
      ∑ k ∈ Finset.range (d + 1),
        (if 2 ^ k - 1 ≤ d then steinbergerCoeff (d - (2 ^ k - 1)) * xi k else 0) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ i ∈ Finset.range (d + 1),
      PowerSeries.coeff i steinbergerSeries * PowerSeries.coeff (d - i) xiTotalSeries =
        ∑ k ∈ Finset.range (d + 1),
          (if 2 ^ k - 1 = d - i then steinbergerCoeff i * xi k else 0) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [coeff_steinbergerSeries, coeff_xiTotalSeries_eq_sum_range (d := d) (by omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hle
  · rw [Finset.sum_eq_single (d - (2 ^ k - 1))]
    · simp [show d - (d - (2 ^ k - 1)) = 2 ^ k - 1 by omega]
    · intro i hi hne
      rw [Finset.mem_range] at hi; simp [show 2 ^ k - 1 ≠ d - i by omega]
    · exact fun hmem ↦ (hmem (Finset.mem_range.2 (by omega))).elim
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; simp [show 2 ^ k - 1 ≠ d - i by omega]

/-- Steinberger's inverse series identity $A(t) \cdot \Xi(t) = 1$ in $\mathcal{A}_*[\![t]\!]$. -/
theorem steinbergerSeries_mul_xiTotalSeries : steinbergerSeries * xiTotalSeries = 1 := by
  ext d; rw [coeff_steinbergerSeries_mul_xiTotalSeries]; cases d with
  | zero => simp
  | succ m => rw [sum_steinbergerCoeff_mul_xi_eq_zero (by omega), PowerSeries.coeff_one]; simp

/-- Uniqueness of Steinberger's inverse series: if $F \cdot \Xi(t) = 1$, then $F = A(t)$. -/
theorem eq_steinbergerSeries_of_mul_xiTotalSeries {F : PowerSeries SteenrodHomology}
    (hF : F * xiTotalSeries = 1) : F = steinbergerSeries := by
  rw [← mul_one F, ← steinbergerSeries_mul_xiTotalSeries, mul_comm steinbergerSeries,
    ← mul_assoc, hF, one_mul]

/-- Constant term $[t^0]\Xi(t) = 1$. -/
@[simp, grind =] lemma coeff_zero_xiTotalSeries : PowerSeries.coeff 0 xiTotalSeries = 1 := by
  simp [xiTotalSeries]

/-- Vanishing of positive even-degree coefficients $[t^{2d}]\Xi(t) = 0$ ($d \ge 1$). -/
lemma coeff_two_mul_xiTotalSeries_of_pos {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff (2 * d) xiTotalSeries = 0 := by
  rw [xiTotalSeries, PowerSeries.coeff_mk]; refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_
  rcases k with _ | m
  · omega
  · have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

/-- Algebraic identity $(A(t) + A(t)^2)\,\Xi(t)^2 = \Xi(t) + 1$ in $\mathcal{A}_*[\![t]\!]$. -/
lemma steinbergerSeries_add_sq_mul_xiTotalSeries_sq :
    (steinbergerSeries + steinbergerSeries ^ 2) * xiTotalSeries ^ 2 = xiTotalSeries + 1 := by
  calc (steinbergerSeries + steinbergerSeries ^ 2) * xiTotalSeries ^ 2
      = (steinbergerSeries * xiTotalSeries) * xiTotalSeries +
          (steinbergerSeries * xiTotalSeries) ^ 2 := by ring
    _ = xiTotalSeries + 1 := by rw [steinbergerSeries_mul_xiTotalSeries, one_mul, one_pow]

/-- Vanishing of all even-degree coefficients of $A(t) + A(t)^2$. -/
lemma coeff_two_mul_steinbergerSeries_add_sq (d : ℕ) :
    PowerSeries.coeff (2 * d) (steinbergerSeries + steinbergerSeries ^ 2) = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hprod : PowerSeries.coeff (2 * d)
        ((steinbergerSeries + steinbergerSeries ^ 2) * xiTotalSeries ^ 2) = 0 := by
      rw [steinbergerSeries_add_sq_mul_xiTotalSeries_sq, map_add]; cases d with
      | zero => simp [CharTwo.add_self_eq_zero]
      | succ m => rw [coeff_two_mul_xiTotalSeries_of_pos (by omega), PowerSeries.coeff_one]; simp
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * d, 0)] at hprod
    · rwa [← Nat.mul_zero 2, coeff_two_mul_sq_charTwo, coeff_zero_xiTotalSeries,
        one_pow, mul_one] at hprod
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hpne (Prod.ext (by omega) h0)
      rcases Nat.even_or_odd p.2 with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show p.1 = 2 * (d - m) by omega, ih (d - m) (by omega), zero_mul]
      · rw [hm, coeff_two_mul_add_one_sq_charTwo, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_antidiagonal.2 (by omega))).elim

/-- Doubling the index of Steinberger's coefficients squares the coefficient: $a_{2d} = a_d^2$. -/
theorem steinbergerCoeff_two_mul (d : ℕ) : steinbergerCoeff (2 * d) = steinbergerCoeff d ^ 2 := by
  have h := coeff_two_mul_steinbergerSeries_add_sq d
  rw [map_add, coeff_two_mul_sq_charTwo, coeff_steinbergerSeries, coeff_steinbergerSeries] at h
  calc steinbergerCoeff (2 * d)
      = (steinbergerCoeff (2 * d) + steinbergerCoeff d ^ 2) + steinbergerCoeff d ^ 2 := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = steinbergerCoeff d ^ 2 := by rw [h, zero_add]

/-- Iterated Frobenius scaling of Steinberger's coefficients: $a_{2^k d} = a_d^{2^k}$. -/
theorem steinbergerCoeff_two_pow_mul (k d : ℕ) :
    steinbergerCoeff (2 ^ k * d) = steinbergerCoeff d ^ (2 ^ k) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1) * d = 2 ^ k * (2 * d) by ring, ih (2 * d), steinbergerCoeff_two_mul,
      ← pow_mul, ← pow_succ']

/-- Evaluation of Steinberger's coefficient at $2^i - 1$: $a_{2^i - 1} = \overline{\xi}_i$. -/
theorem steinbergerCoeff_two_pow_sub_one (i : ℕ) : steinbergerCoeff (2 ^ i - 1) = xiBar i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      have h2m : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos m)
      have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      rw [steinbergerCoeff_of_pos (by omega), xiBar_succ,
        ← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m + 1 ≤ 2 ^ (m + 1) - 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk; have hkle : 2 ^ k - 1 ≤ 2 ^ (m + 1) - 1 := by
          have : 2 ^ k ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) hk.2; omega
        have hsub : 2 ^ (m + 1) - 1 - (2 ^ k - 1) = 2 ^ k * (2 ^ (m + 1 - k) - 1) := by
          have hpow : 2 ^ k * 2 ^ (m + 1 - k) = 2 ^ (m + 1) := by
            rw [← pow_add, Nat.add_sub_of_le hk.2]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.mul_sub_one, hpow]; omega
        rw [ite_eq_left hkle, hsub, steinbergerCoeff_two_pow_mul, ih (m + 1 - k) (by omega)]
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hpow : 2 ^ (m + 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        simp [show ¬ 2 ^ k - 1 ≤ 2 ^ (m + 1) - 1 by omega]

/-! ### Total Dyer–Lashof series and closed-form operations on $\mathcal{A}_*$ -/
/-- Total Dyer–Lashof series predicate for $x \in \mathcal{A}_*$ in topological degree $d$. -/
class IsDyerLashofSeries (d : ℕ) (x : SteenrodHomology)
    (f : PowerSeries SteenrodHomology) : Prop where
  /-- Homogeneity of $[t^s]f$ in topological degree $d + s$. -/
  homog : ∀ s : ℕ, (PowerSeries.coeff s f).IsWeightedHomogeneous steenrodWeight (d + s)
  /-- Instability vanishing $[t^s]f = 0$ for $s < d$. -/
  eq_zero_of_lt : ∀ {s : ℕ}, s < d → PowerSeries.coeff s f = 0
  /-- Instability squaring $[t^d]f = x^2$. -/
  coeff_self : PowerSeries.coeff d f = x ^ 2

/-- Characterization of `IsDyerLashofSeries d x f` by homogeneity, lower-degree vanishing, and
instability squaring. -/
@[simp, grind =] theorem isDyerLashofSeries_iff (d : ℕ) (x : SteenrodHomology)
    (f : PowerSeries SteenrodHomology) :
    IsDyerLashofSeries d x f ↔
      (∀ s, (PowerSeries.coeff s f).IsWeightedHomogeneous steenrodWeight (d + s)) ∧
        (∀ s, s < d → PowerSeries.coeff s f = 0) ∧
        PowerSeries.coeff d f = x ^ 2 :=
  ⟨fun h ↦ ⟨h.homog, fun _ hs ↦ h.eq_zero_of_lt hs, h.coeff_self⟩,
    fun ⟨hh, hlt, hsq⟩ ↦ ⟨hh, fun hs ↦ hlt _ hs, hsq⟩⟩

/-- Non-tautology witness: the zero power series fails `IsDyerLashofSeries` on $\xi_1 \ne 0$. -/
theorem not_isDyerLashofSeries_one_xi_one_zero : ¬ IsDyerLashofSeries 1 (xi 1) 0 := by
  intro h; have h0 := h.coeff_self; rw [map_zero, xi_succ] at h0
  have heval : MvPolynomial.eval (fun _ ↦ (1 : ZMod 2)) (MvPolynomial.X 0 ^ 2) = 1 := by simp
  rw [← h0, map_zero] at heval; exact zero_ne_one heval

/-- The zero power series is a total Dyer–Lashof series for $0$ in every degree $d$. -/
instance instIsDyerLashofSeriesZero (d : ℕ) : IsDyerLashofSeries d 0 0 where
  homog _ := by simp [MvPolynomial.isWeightedHomogeneous_zero]
  eq_zero_of_lt _ := by simp
  coeff_self := by simp

/-- The zero power series realizes `IsDyerLashofSeries d 0 0`. -/
lemma IsDyerLashofSeries.zero (d : ℕ) : IsDyerLashofSeries d 0 0 := inferInstance

/-- Total Dyer–Lashof series in degree $d$ are closed under addition. -/
theorem IsDyerLashofSeries.add {d : ℕ} {x y : SteenrodHomology} {f g : PowerSeries SteenrodHomology}
    (hf : IsDyerLashofSeries d x f) (hg : IsDyerLashofSeries d y g) :
    IsDyerLashofSeries d (x + y) (f + g) where
  homog s := by rw [map_add]; exact (hf.homog s).add (hg.homog s)
  eq_zero_of_lt hs := by rw [map_add, hf.eq_zero_of_lt hs, hg.eq_zero_of_lt hs, add_zero]
  coeff_self := by rw [map_add, hf.coeff_self, hg.coeff_self, CharTwo.add_sq]

/-- Total Dyer–Lashof series in degree $d$ are closed under finite sums. -/
lemma IsDyerLashofSeries.sum {ι : Type*} (S : Finset ι) (d : ℕ)
    (x : ι → SteenrodHomology) (f : ι → PowerSeries SteenrodHomology)
    (h : ∀ i ∈ S, IsDyerLashofSeries d (x i) (f i)) :
    IsDyerLashofSeries d (∑ i ∈ S, x i) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsDyerLashofSeries.zero d
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Total Dyer–Lashof series are closed under multiplication. -/
theorem IsDyerLashofSeries.mul {d e : ℕ} {x y : SteenrodHomology}
    {f g : PowerSeries SteenrodHomology} (hf : IsDyerLashofSeries d x f)
    (hg : IsDyerLashofSeries e y g) : IsDyerLashofSeries (d + e) (x * y) (f * g) where
  homog s := by
    rw [PowerSeries.coeff_mul]; refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; convert (hf.homog p.1).mul (hg.homog p.2) using 1; omega
  eq_zero_of_lt hs := by
    rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rcases lt_or_ge p.1 d with hp1 | hp1
    · rw [hf.eq_zero_of_lt hp1, zero_mul]
    · rw [hg.eq_zero_of_lt (by omega), mul_zero]
  coeff_self := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, e)]
    · rw [hf.coeff_self, hg.coeff_self, mul_pow]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp; rcases lt_or_ge p.1 d with hp1 | hp1
      · rw [hf.eq_zero_of_lt hp1, zero_mul]
      · have hp2 : p.2 < e := Nat.lt_of_le_of_ne (by omega) fun h ↦ hpne (Prod.ext (by omega) h)
        rw [hg.eq_zero_of_lt hp2, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_antidiagonal.2 rfl)).elim

/-- Total Dyer–Lashof series are closed under $2^k$-th powers. -/
theorem IsDyerLashofSeries.pow_two_pow {d : ℕ} {x : SteenrodHomology}
    {f : PowerSeries SteenrodHomology} (hf : IsDyerLashofSeries d x f) (k : ℕ) :
    IsDyerLashofSeries (2 ^ k * d) (x ^ (2 ^ k)) (f ^ (2 ^ k)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [show 2 ^ (k + 1) * d = 2 ^ k * d + 2 ^ k * d by ring,
      show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, pow_add, pow_add]
    exact ih.mul ih

/-- Steinberger's total Dyer–Lashof series $\overline{\Sigma}_i(t)$ for $\overline{\xi}_i$. -/
noncomputable def steenrodConjSeries (i : ℕ) : PowerSeries SteenrodHomology :=
  PowerSeries.mk fun s ↦
    if s = 0 then 0
    else if s % (2 ^ i) = 0 ∨ s % (2 ^ i) = 2 ^ i - 1 then steinbergerCoeff (s + 2 ^ i - 1)
    else 0

/-- Definitional expansion of `steenrodConjSeries`. -/
lemma steenrodConjSeries_def (i : ℕ) : steenrodConjSeries i =
      PowerSeries.mk fun s ↦
        if s = 0 then 0
        else if s % (2 ^ i) = 0 ∨ s % (2 ^ i) = 2 ^ i - 1 then steinbergerCoeff (s + 2 ^ i - 1)
        else 0 := rfl

/-- The $s$-th coefficient of Steinberger's conjugate series $\overline{\Sigma}_i(t)$. -/
@[simp, grind =] lemma coeff_steenrodConjSeries (i s : ℕ) :
    PowerSeries.coeff s (steenrodConjSeries i) =
      if s = 0 then 0
      else if s % (2 ^ i) = 0 ∨ s % (2 ^ i) = 2 ^ i - 1 then steinbergerCoeff (s + 2 ^ i - 1)
      else 0 := PowerSeries.coeff_mk s _

/-- $\overline{\Sigma}_i(t)$ is a total Dyer–Lashof series for $\overline{\xi}_i$ ($i \ge 1$). -/
theorem isDyerLashofSeries_steenrodConjSeries {i : ℕ} (hi : 1 ≤ i) :
    IsDyerLashofSeries (2 ^ i - 1) (xiBar i) (steenrodConjSeries i) where
  homog s := by
    rw [coeff_steenrodConjSeries]; split_ifs
    · exact MvPolynomial.isWeightedHomogeneous_zero (ZMod 2) steenrodWeight (2 ^ i - 1 + s)
    · have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      exact (show s + 2 ^ i - 1 = 2 ^ i - 1 + s by omega) ▸
        isWeightedHomogeneous_steinbergerCoeff (s + 2 ^ i - 1)
    · exact MvPolynomial.isWeightedHomogeneous_zero (ZMod 2) steenrodWeight (2 ^ i - 1 + s)
  eq_zero_of_lt {s} hs := by
    rw [coeff_steenrodConjSeries]; split_ifs with hs0 hmod
    · rfl
    · exfalso; rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ i)] at hmod; omega
    · rfl
  coeff_self := by
    rw [coeff_steenrodConjSeries]; have h2i : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    have hcond : (2 ^ i - 1) % (2 ^ i) = 0 ∨ (2 ^ i - 1) % (2 ^ i) = 2 ^ i - 1 :=
      Or.inr (Nat.mod_eq_of_lt (by omega))
    rw [ite_eq_right (by omega), ite_eq_left hcond,
      show 2 ^ i - 1 + 2 ^ i - 1 = 2 * (2 ^ i - 1) by omega,
      steinbergerCoeff_two_mul, steinbergerCoeff_two_pow_sub_one]

/-- Total Dyer–Lashof series $\Sigma_i(t)$ for the Milnor polynomial generators $\xi_i$. -/
noncomputable def steenrodGenSeries : ℕ → PowerSeries SteenrodHomology
  | 0 => 0
  | i + 1 =>
      steenrodConjSeries (i + 1) +
        (Finset.Icc 1 i).attach.sum fun ⟨k, _⟩ ↦
          steenrodConjSeries (i + 1 - k) ^ (2 ^ k) * steenrodGenSeries k
decreasing_by
  rename_i hk
  have hk2 : k ≤ i := (Finset.mem_Icc.1 hk).2; omega

/-- Degree-$0$ normalization $\Sigma_0(t) = 0$. -/
@[simp, grind =] lemma steenrodGenSeries_zero : steenrodGenSeries 0 = 0 := by rw [steenrodGenSeries]

/-- Recurrence expansion of $\Sigma_{i+1}(t)$ via conjugate series $\overline{\Sigma}_j(t)$. -/
lemma steenrodGenSeries_succ (i : ℕ) : steenrodGenSeries (i + 1) =
      steenrodConjSeries (i + 1) +
        ∑ k ∈ Finset.Icc 1 i, steenrodConjSeries (i + 1 - k) ^ (2 ^ k) * steenrodGenSeries k := by
  conv_lhs => rw [steenrodGenSeries]
  rw [Finset.sum_attach (Finset.Icc 1 i)
    (fun k ↦ steenrodConjSeries (i + 1 - k) ^ (2 ^ k) * steenrodGenSeries k)]

/-- For $i \ge 1$, $\Sigma_i(t)$ is a total Dyer–Lashof series for $\xi_i$ in degree $2^i - 1$. -/
theorem isDyerLashofSeries_steenrodGenSeries {i : ℕ} (hi : 1 ≤ i) :
    IsDyerLashofSeries (2 ^ i - 1) (xi i) (steenrodGenSeries i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [xi_succ_eq_xiBar_add_sum, steenrodGenSeries_succ]
    refine (isDyerLashofSeries_steenrodConjSeries (by omega)).add ?_
    refine IsDyerLashofSeries.sum (Finset.Icc 1 m) (2 ^ (m + 1) - 1)
      (fun k ↦ xiBar (m + 1 - k) ^ (2 ^ k) * xi k)
      (fun k ↦ steenrodConjSeries (m + 1 - k) ^ (2 ^ k) * steenrodGenSeries k) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; have hpow : 2 ^ k * 2 ^ (m + 1 - k) = 2 ^ (m + 1) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← show 2 ^ k * (2 ^ (m + 1 - k) - 1) + (2 ^ k - 1) = 2 ^ (m + 1) - 1 by
      rw [Nat.mul_sub_one, hpow]; omega]
    exact ((isDyerLashofSeries_steenrodConjSeries (by omega)).pow_two_pow k).mul
      (ih k (by omega) hk.1)

/-- Non-vacuity witness: $\xi_1 \ne 0$ and $\Sigma_1(t)$ realize `IsDyerLashofSeries` at $d = 1$. -/
theorem exists_isDyerLashofSeries : ∃ d : ℕ, 0 < d ∧ ∃ x : SteenrodHomology, x ≠ 0 ∧
      ∃ f : PowerSeries SteenrodHomology, IsDyerLashofSeries d x f :=
  ⟨1, by decide, xi 1, MvPolynomial.X_ne_zero 0, steenrodGenSeries 1,
    isDyerLashofSeries_steenrodGenSeries (i := 1) le_rfl⟩

/-- Generator Dyer–Lashof coefficients $q^{\mathcal{A}}(s, k) = [t^s]\Sigma_{k+1}(t)$. -/
noncomputable def steenrodGenQ (s k : ℕ) : SteenrodHomology :=
  PowerSeries.coeff s (steenrodGenSeries (k + 1))

/-- Definitional expansion of `steenrodGenQ`. -/
lemma steenrodGenQ_def (s k : ℕ) :
    steenrodGenQ s k = PowerSeries.coeff s (steenrodGenSeries (k + 1)) := rfl

/-- Weighted homogeneity of `steenrodGenQ s k` in degree `steenrodWeight k + s`. -/
lemma isWeightedHomogeneous_steenrodGenQ (s k : ℕ) :
    (steenrodGenQ s k).IsWeightedHomogeneous steenrodWeight (steenrodWeight k + s) :=
  (isDyerLashofSeries_steenrodGenSeries (i := k + 1) (by omega)).homog s

/-- Instability squaring on generators: $q^{\mathcal{A}}(w_{\mathcal{A}}(k), k) = X_k^2$. -/
@[simp, grind =] lemma steenrodGenQ_self (k : ℕ) :
    steenrodGenQ (steenrodWeight k) k = MvPolynomial.X k ^ 2 :=
  (isDyerLashofSeries_steenrodGenSeries (i := k + 1) (by omega)).coeff_self

/-- Instability vanishing $q^{\mathcal{A}}(s, k) = 0$ for $s < w_{\mathcal{A}}(k)$. -/
lemma steenrodGenQ_eq_zero_of_lt {s k : ℕ} (h : s < steenrodWeight k) : steenrodGenQ s k = 0 :=
  (isDyerLashofSeries_steenrodGenSeries (i := k + 1) (by omega)).eq_zero_of_lt h

/-- Degree-$0$ vanishing $q^{\mathcal{A}}(0, k) = 0$ on all polynomial generators. -/
@[simp, grind =] lemma steenrodGenQ_zero (k : ℕ) : steenrodGenQ 0 k = 0 :=
  steenrodGenQ_eq_zero_of_lt (steenrodWeight_pos k)

/-- Scoped `DyerLashofOps` instance on $\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$. -/
noncomputable scoped instance instDyerLashofOps : DyerLashofOps SteenrodHomology :=
  DyerLashofOps.ofMvPolynomial steenrodGenQ

/-- Evaluation of `DyerLashofOps.dyerLashof` on `SteenrodHomology` via `mvPolyDyerLashof`. -/
lemma dyerLashof_eq_mvPolyDyerLashof (s : ℕ) (p : SteenrodHomology) :
    DyerLashofOps.dyerLashof s p = mvPolyDyerLashof steenrodGenQ s p := rfl

/-- On positive Milnor generators ($i \ge 1$), $\mathcal{Q}(\xi_i) = \Sigma_i(t)$. -/
lemma mvPolyTotalQ_xi_of_pos {i : ℕ} (hi : 1 ≤ i) :
    mvPolyTotalQ steenrodGenQ (xi i) = steenrodGenSeries i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; refine PowerSeries.ext fun s ↦ ?_
  rw [← mvPolyDyerLashof_apply, xi_succ, mvPolyDyerLashof_X, steenrodGenQ_def]

/-- On Milnor conjugates ($i \ge 1$), $\mathcal{Q}(\overline{\xi}_i) = \overline{\Sigma}_i(t)$. -/
theorem mvPolyTotalQ_xiBar_of_pos {i : ℕ} (hi : 1 ≤ i) :
    mvPolyTotalQ steenrodGenQ (xiBar i) = steenrodConjSeries i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [xiBar_succ_eq_xi_add_sum, map_add, map_sum,
      mvPolyTotalQ_xi_of_pos (by omega), steenrodGenSeries_succ]
    have hsum : (∑ k ∈ Finset.Icc 1 m,
          (mvPolyTotalQ steenrodGenQ) (xiBar (m + 1 - k) ^ 2 ^ k * xi k)) =
        ∑ k ∈ Finset.Icc 1 m, steenrodConjSeries (m + 1 - k) ^ 2 ^ k * steenrodGenSeries k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [map_mul, map_pow, ih (m + 1 - k) (by omega) (by omega), mvPolyTotalQ_xi_of_pos hk.1]
    rw [hsum, add_assoc]; ext s; rw [map_add, map_add, CharTwo.add_self_eq_zero, add_zero]

/-- **Steinberger's closed-form formula** for $Q^s \overline{\xi}_i$ ($i \ge 1$, $s \ge 1$). -/
theorem dyerLashof_xiBar {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) :
    DyerLashofOps.dyerLashof s (xiBar i) =
      if s % (2 ^ i) = 0 ∨ s % (2 ^ i) = 2 ^ i - 1 then steinbergerCoeff (s + 2 ^ i - 1)
      else 0 := by
  rw [dyerLashof_eq_mvPolyDyerLashof, mvPolyDyerLashof_apply,
    mvPolyTotalQ_xiBar_of_pos hi, coeff_steenrodConjSeries, ite_eq_right (by omega : s ≠ 0)]

/-- For every $s \ge 1$, $Q^s \xi_1 = a_{s + 1}$ in $\mathcal{A}_*$. -/
theorem dyerLashof_xi_one_eq_steinbergerCoeff {s : ℕ} (hs : 1 ≤ s) :
    DyerLashofOps.dyerLashof s (xi 1) = steinbergerCoeff (s + 1) := by
  rw [← xiBar_one, dyerLashof_xiBar (le_refl 1) hs,
    ite_eq_left (by omega : s % 2 ^ 1 = 0 ∨ s % 2 ^ 1 = 2 ^ 1 - 1)]
  rfl

/-- Expressing Steinberger coefficients via $Q^{d-1}\xi_1$. -/
theorem steinbergerCoeff_eq_dyerLashof_xi_one (d : ℕ) : steinbergerCoeff d =
      if d = 0 then 1 else if d = 1 then xi 1 else DyerLashofOps.dyerLashof (d - 1) (xi 1) := by
  rcases d with _ | _ | m <;> simp [steinbergerCoeff_one, dyerLashof_xi_one_eq_steinbergerCoeff]

/-- Expressing $Q^s \overline{\xi}_i$ ($i \ge 1$, $s \ge 1$) via $Q^{s + 2^i - 2} \xi_1$. -/
theorem dyerLashof_xiBar_eq_dyerLashof_xi_one {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) :
    DyerLashofOps.dyerLashof s (xiBar i) =
      if s % (2 ^ i) = 0 ∨ s % (2 ^ i) = 2 ^ i - 1 then
        DyerLashofOps.dyerLashof (s + 2 ^ i - 2) (xi 1)
      else 0 := by
  rw [dyerLashof_xiBar hi hs]; split_ifs with hmod
  · have hge : 2 ^ i - 1 ≤ s := hmod.elim
      (fun h0 ↦ by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0); omega)
      (fun h1 ↦ by have := Nat.mod_le s (2 ^ i); omega)
    have h2i : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    rw [dyerLashof_xi_one_eq_steinbergerCoeff (by omega)]; congr 1; omega
  · rfl

/-- Degree-$0$ vanishing on Milnor conjugates: $Q^0 \overline{\xi}_i = 0$ for all $i \ge 1$. -/
@[simp, grind =] theorem dyerLashof_zero_xiBar {i : ℕ} (hi : 1 ≤ i) :
    DyerLashofOps.dyerLashof 0 (xiBar i) = 0 := by
  rw [dyerLashof_eq_mvPolyDyerLashof, mvPolyDyerLashof_apply,
    mvPolyTotalQ_xiBar_of_pos hi, coeff_steenrodConjSeries]
  simp

/-- Inductive stepping $Q^{2^i} \overline{\xi}_i = \overline{\xi}_{i+1}$ for $i \ge 1$. -/
theorem dyerLashof_two_pow_xiBar {i : ℕ} (hi : 1 ≤ i) :
    DyerLashofOps.dyerLashof (2 ^ i) (xiBar i) = xiBar (i + 1) := by
  rw [dyerLashof_xiBar hi Nat.one_le_two_pow,
    ite_eq_left (Or.inl (Nat.mod_self (2 ^ i)))]
  have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
  rw [show 2 ^ i + 2 ^ i - 1 = 2 ^ (i + 1) - 1 by omega, steinbergerCoeff_two_pow_sub_one]

/-- Low-degree evaluation $Q^2 \overline{\xi}_1 = \overline{\xi}_2$. -/
theorem dyerLashof_two_xiBar_one : DyerLashofOps.dyerLashof 2 (xiBar 1) = xiBar 2 :=
  dyerLashof_two_pow_xiBar (le_refl 1)

/-- Sharpness of $s \ge 1$: $Q^0 \overline{\xi}_2 \ne Q^{0 + 2^2 - 2} \xi_1$. -/
theorem dyerLashof_zero_xiBar_two_ne :
    DyerLashofOps.dyerLashof 0 (xiBar 2) ≠ DyerLashofOps.dyerLashof (0 + 2 ^ 2 - 2) (xi 1) := by
  rw [dyerLashof_zero_xiBar (by decide : 1 ≤ 2)]; simp only [zero_add, Nat.reducePow, Nat.reduceSub]
  rw [← xiBar_one, dyerLashof_two_xiBar_one, xiBar_two]; intro h0
  have heval : MvPolynomial.eval (fun k ↦ if k = 1 then (1 : ZMod 2) else 0)
      (xi 2 + xi 1 ^ 3) = 1 := by rw [xi_succ, xi_succ]; simp
  rw [← h0, map_zero] at heval; exact zero_ne_one heval

/-- Low-degree evaluation $Q^3 \overline{\xi}_1 = \overline{\xi}_1^4$. -/
theorem dyerLashof_three_xiBar_one : DyerLashofOps.dyerLashof 3 (xiBar 1) = xiBar 1 ^ 4 := by
  rw [dyerLashof_xiBar (le_refl 1) (by decide), ite_eq_left (by decide),
    show 3 + 2 ^ 1 - 1 = 2 ^ 2 * (2 ^ 1 - 1) from rfl, steinbergerCoeff_two_pow_mul,
    steinbergerCoeff_two_pow_sub_one]; rfl

/-- Low-degree evaluation $Q^4 \overline{\xi}_1 = \overline{\xi}_1^2 \overline{\xi}_2$. -/
theorem dyerLashof_four_xiBar_one :
    DyerLashofOps.dyerLashof 4 (xiBar 1) = xiBar 1 ^ 2 * xiBar 2 := by
  rw [dyerLashof_xiBar (le_refl 1) (by decide), ite_eq_left (by decide)]
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub]; rw [steinbergerCoeff_of_pos (by decide),
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right (by decide : 2 ≤ 5))]
  · rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide)]
    have h4 : steinbergerCoeff 4 = xi 1 ^ 4 := by
      simpa [steinbergerCoeff_one] using steinbergerCoeff_two_pow_mul 2 1
    have h2 : steinbergerCoeff 2 = xi 1 ^ 2 := by
      simpa [steinbergerCoeff_one] using steinbergerCoeff_two_mul 1
    simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, h4, h2,
      xiBar_one, xiBar_two]
    ring
  · intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    simp [show ¬ 2 ^ k - 1 ≤ 5 by omega]

/-- Low-degree evaluation $Q^5 \overline{\xi}_1 = \overline{\xi}_2^2$. -/
theorem dyerLashof_five_xiBar_one : DyerLashofOps.dyerLashof 5 (xiBar 1) = xiBar 2 ^ 2 := by
  rw [dyerLashof_xiBar (le_refl 1) (by decide), ite_eq_left (by decide),
    show 5 + 2 ^ 1 - 1 = 2 * (2 ^ 2 - 1) from rfl, steinbergerCoeff_two_mul,
    steinbergerCoeff_two_pow_sub_one]

/-- Degree-$16$ evaluation $Q^{16} \overline{\xi}_4 = \overline{\xi}_5$. -/
theorem dyerLashof_sixteen_xiBar_four : DyerLashofOps.dyerLashof 16 (xiBar 4) = xiBar 5 :=
  dyerLashof_two_pow_xiBar (i := 4) (by decide)

/-- Frobenius Cartan evaluation $Q^4(\overline{\xi}_1^2) = \overline{\xi}_2^2$. -/
theorem dyerLashof_four_xiBar_one_sq : DyerLashofOps.dyerLashof 4 (xiBar 1 ^ 2) = xiBar 2 ^ 2 := by
  rw [DyerLashofOps.dyerLashof_two_mul_sq 2 (xiBar 1), dyerLashof_two_xiBar_one]

/-! ### Augmentation ideal, decomposables, Thom orientation, and indecomposability -/
/-- Augmentation ideal $I = \ker(\epsilon) \triangleleft \mathcal{A}_*$. -/
noncomputable def augmentationIdeal : Ideal SteenrodHomology :=
  RingHom.ker MvPolynomial.constantCoeff

/-- Definitional expansion of `augmentationIdeal`. -/
lemma augmentationIdeal_def : augmentationIdeal = RingHom.ker MvPolynomial.constantCoeff := rfl

/-- Membership in `augmentationIdeal` is equivalent to vanishing constant term. -/
@[simp, grind =] lemma mem_augmentationIdeal_iff (f : SteenrodHomology) :
    f ∈ augmentationIdeal ↔ MvPolynomial.constantCoeff f = 0 := Iff.rfl

/-- Every positive-index Milnor generator $\xi_i$ ($i \ge 1$) lies in `augmentationIdeal`. -/
lemma xi_mem_augmentationIdeal {i : ℕ} (hi : 1 ≤ i) : xi i ∈ augmentationIdeal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [xi_succ, mem_augmentationIdeal_iff, MvPolynomial.constantCoeff_X]

private lemma constantCoeff_eq_zero_of_isWeightedHomogeneous {w : ℕ → ℕ}
    {f : MvPolynomial ℕ (ZMod 2)} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) (hd : 1 ≤ d) :
    MvPolynomial.constantCoeff f = 0 := by
  change f.coeff 0 = 0; by_contra hne
  have h0 : (0 : ℕ →₀ ℕ).weight w = d := hf hne; simp only [map_zero] at h0; omega

/-- Positive-degree weighted homogeneous elements of $\mathcal{A}_*$ lie in $I$. -/
theorem mem_augmentationIdeal_of_isWeightedHomogeneous {f : SteenrodHomology} {d : ℕ}
    (hf : f.IsWeightedHomogeneous steenrodWeight d) (hd : 1 ≤ d) : f ∈ augmentationIdeal :=
  constantCoeff_eq_zero_of_isWeightedHomogeneous hf hd

/-- Every positive-index Milnor conjugate $\overline{\xi}_i$ ($i \ge 1$) lies in
`augmentationIdeal`. -/
lemma xiBar_mem_augmentationIdeal {i : ℕ} (hi : 1 ≤ i) : xiBar i ∈ augmentationIdeal := by
  have h2i : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  exact mem_augmentationIdeal_of_isWeightedHomogeneous (isWeightedHomogeneous_xiBar i) (by omega)

/-- Every generator Dyer–Lashof coefficient `steenrodGenQ s k` has zero constant term. -/
@[simp, grind =] lemma constantCoeff_steenrodGenQ (s k : ℕ) :
    MvPolynomial.constantCoeff (steenrodGenQ s k) = 0 := by
  have h := steenrodWeight_pos k; exact mem_augmentationIdeal_of_isWeightedHomogeneous
    (isWeightedHomogeneous_steenrodGenQ s k) (by omega)

/-- Constant term of $Q^s(f)$: equals $\epsilon(f)$ when $s = 0$ and $0$ otherwise. -/
lemma constantCoeff_dyerLashof (f : SteenrodHomology) (s : ℕ) :
    MvPolynomial.constantCoeff (DyerLashofOps.dyerLashof s f) =
      if s = 0 then MvPolynomial.constantCoeff f else 0 := by
  induction f using MvPolynomial.induction_on generalizing s with
  | C a => rw [dyerLashof_eq_mvPolyDyerLashof, mvPolyDyerLashof_C]; split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp s, hq s]; split_ifs <;> simp [map_add]
  | mul_X p k _ =>
    rw [DyerLashofOps.dyerLashof_mul, map_sum, map_mul, MvPolynomial.constantCoeff_X,
      mul_zero, ite_self]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_mul, dyerLashof_eq_mvPolyDyerLashof (s - r), mvPolyDyerLashof_X,
      constantCoeff_steenrodGenQ, mul_zero]

/-- The augmentation ideal $I \triangleleft \mathcal{A}_*$ is invariant under every $Q^s$. -/
theorem dyerLashof_mem_augmentationIdeal (s : ℕ) {f : SteenrodHomology}
    (hf : f ∈ augmentationIdeal) : DyerLashofOps.dyerLashof s f ∈ augmentationIdeal := by
  rw [mem_augmentationIdeal_iff] at hf ⊢; rw [constantCoeff_dyerLashof, hf, ite_self]

/-- Decomposable ideal $I^2 \triangleleft \mathcal{A}_*$. -/
noncomputable def decomposableIdeal : Ideal SteenrodHomology := augmentationIdeal ^ 2

/-- Definitional expansion of `decomposableIdeal`. -/
lemma decomposableIdeal_def : decomposableIdeal = augmentationIdeal ^ 2 := rfl

/-- A scalar constant `MvPolynomial.C a` lies in `decomposableIdeal` if and only if $a = 0$. -/
@[simp, grind =] lemma C_mem_decomposableIdeal_iff (a : ZMod 2) :
    MvPolynomial.C a ∈ decomposableIdeal ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ by simp⟩
  simpa using Ideal.pow_le_self (by decide : 2 ≠ 0) h

/-- The decomposable ideal $I^2 \triangleleft \mathcal{A}_*$ is invariant under every $Q^s$. -/
theorem dyerLashof_mem_decomposableIdeal (s : ℕ) {f : SteenrodHomology}
    (hf : f ∈ decomposableIdeal) : DyerLashofOps.dyerLashof s f ∈ decomposableIdeal :=
  DyerLashofOps.dyerLashof_mem_sq_of_mapsTo
    (fun r _ hx ↦ dyerLashof_mem_augmentationIdeal r hx) s hf

/-- Congruence $\overline{\xi}_i - \xi_i \in I^2$ modulo decomposables ($i \in \mathbb{N}$). -/
theorem xiBar_sub_xi_mem_decomposableIdeal (i : ℕ) : xiBar i - xi i ∈ decomposableIdeal := by
  cases i with
  | zero => rw [xiBar_zero, xi_zero, sub_self]; exact Ideal.zero_mem decomposableIdeal
  | succ m =>
    have hsub : xiBar (m + 1) - xi (m + 1) =
        ∑ k ∈ Finset.Icc 1 m, xiBar (m + 1 - k) ^ (2 ^ k) * xi k := by
      rw [xiBar_succ_eq_xi_add_sum, add_sub_cancel_left]
    rw [hsub, decomposableIdeal_def, sq]; refine Ideal.sum_mem _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; exact Ideal.mul_mem_mul
      (Ideal.pow_mem_of_mem _ (xiBar_mem_augmentationIdeal (by omega)) _ (Nat.two_pow_pos k))
      (xi_mem_augmentationIdeal hk.1)

/-- Stepping congruence modulo decomposables: $Q^{2^i} \xi_i - \xi_{i+1} \in I^2$ for $i \ge 1$. -/
theorem dyerLashof_two_pow_xi_sub_xi_succ_mem_decomposableIdeal {i : ℕ} (hi : 1 ≤ i) :
    DyerLashofOps.dyerLashof (2 ^ i) (xi i) - xi (i + 1) ∈ decomposableIdeal := by
  have heq : DyerLashofOps.dyerLashof (2 ^ i) (xi i) - xi (i + 1) =
      (xiBar (i + 1) - xi (i + 1)) - DyerLashofOps.dyerLashof (2 ^ i) (xiBar i - xi i) := by
    rw [map_sub, dyerLashof_two_pow_xiBar hi]; ring
  rw [heq]; exact Ideal.sub_mem _ (xiBar_sub_xi_mem_decomposableIdeal (i + 1))
    (dyerLashof_mem_decomposableIdeal (2 ^ i) (xiBar_sub_xi_mem_decomposableIdeal i))

private lemma finsupp_eq_zero_or_single_or_add_two (m : ℕ →₀ ℕ) :
    m = 0 ∨ (∃ k, m = Finsupp.single k 1) ∨
      ∃ k₁ k₂ m', m = Finsupp.single k₁ 1 + Finsupp.single k₂ 1 + m' := by
  induction m using Finsupp.induction with
  | zero => exact Or.inl rfl
  | single_add a b s _ hb ih =>
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hb) with rfl | hgt
    · rcases ih with rfl | ⟨k, rfl⟩ | ⟨k₁, k₂, m', rfl⟩
      · exact Or.inr (Or.inl ⟨a, by simp⟩)
      · exact Or.inr (Or.inr ⟨a, k, 0, by simp⟩)
      · refine Or.inr (Or.inr ⟨k₁, k₂, Finsupp.single a 1 + m', ?_⟩); abel
    · refine Or.inr (Or.inr ⟨a, a, Finsupp.single a (b - 2) + s, ?_⟩)
      conv_lhs => rw [show b = 1 + 1 + (b - 2) by omega]
      simp only [Finsupp.single_add, add_assoc]

private lemma monomial_add_two_mem_decomposableIdeal (k₁ k₂ : ℕ) (m' : ℕ →₀ ℕ) (r : ZMod 2) :
    MvPolynomial.monomial (Finsupp.single k₁ 1 + Finsupp.single k₂ 1 + m') r ∈
      decomposableIdeal := by
  have hmon : MvPolynomial.monomial (Finsupp.single k₁ 1 + Finsupp.single k₂ 1 + m') r =
      MvPolynomial.monomial m' r * (xi (k₁ + 1) * xi (k₂ + 1)) := by
    rw [xi_succ, xi_succ, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, add_comm _ m', mul_one, mul_one]
  rw [hmon, decomposableIdeal_def, sq]; exact Ideal.mul_mem_left _ _
    (Ideal.mul_mem_mul (xi_mem_augmentationIdeal (by omega))
      (xi_mem_augmentationIdeal (by omega)))

/-- Outside degrees $2^i - 1$, every $w_{\mathcal{A}}$-homogeneous polynomial lies in $I^2$. -/
theorem mem_decomposableIdeal_of_isWeightedHomogeneous {f : SteenrodHomology} {d : ℕ}
    (hf : f.IsWeightedHomogeneous steenrodWeight d) (hd : ∀ i, 2 ^ i - 1 ≠ d) :
    f ∈ decomposableIdeal := by
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ ↦ p ∈ decomposableIdeal) (Ideal.zero_mem decomposableIdeal)
    (fun _ _ _ _ hp hq ↦ Ideal.add_mem decomposableIdeal hp hq) (fun m r hm ↦ ?_) hf
  rcases finsupp_eq_zero_or_single_or_add_two m with rfl | ⟨k, rfl⟩ | ⟨k₁, k₂, m', rfl⟩
  · simp only [map_zero] at hm; exact (hd 0 hm).elim
  · simp only [Finsupp.weight_single, one_smul, steenrodWeight_def] at hm
    exact (hd (k + 1) hm).elim
  · exact monomial_add_two_mem_decomposableIdeal k₁ k₂ m' r

private lemma two_pow_sub_one_ne_of_between {a d : ℕ} (h1 : 2 ^ a - 1 < d)
    (h2 : d < 2 ^ (a + 1) - 1) (i : ℕ) : 2 ^ i - 1 ≠ d := by
  rcases le_or_gt i a with hle | hgt
  · have : 2 ^ i ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle; omega
  · have : 2 ^ (a + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt; omega

/-- Every weighted homogeneous element of $\mathcal{A}_*$ of degree $5$ lies in $I^2$. -/
theorem mem_decomposableIdeal_of_degree_five {f : SteenrodHomology}
    (hf : f.IsWeightedHomogeneous steenrodWeight 5) : f ∈ decomposableIdeal :=
  mem_decomposableIdeal_of_isWeightedHomogeneous hf
    (two_pow_sub_one_ne_of_between (a := 2) (by decide) (by decide))

/-- Every weighted homogeneous element of $\mathcal{A}_*$ of degree $11$ lies in $I^2$. -/
theorem mem_decomposableIdeal_of_degree_eleven {f : SteenrodHomology}
    (hf : f.IsWeightedHomogeneous steenrodWeight 11) : f ∈ decomposableIdeal :=
  mem_decomposableIdeal_of_isWeightedHomogeneous hf
    (two_pow_sub_one_ne_of_between (a := 3) (by decide) (by decide))

/-- Every weighted homogeneous element of $\mathcal{A}_*$ of degree $13$ lies in $I^2$. -/
theorem mem_decomposableIdeal_of_degree_thirteen {f : SteenrodHomology}
    (hf : f.IsWeightedHomogeneous steenrodWeight 13) : f ∈ decomposableIdeal :=
  mem_decomposableIdeal_of_isWeightedHomogeneous hf
    (two_pow_sub_one_ne_of_between (a := 3) (by decide) (by decide))

/-- Every weighted homogeneous element of $\mathcal{A}_*$ of degree $14$ lies in $I^2$. -/
theorem mem_decomposableIdeal_of_degree_fourteen {f : SteenrodHomology}
    (hf : f.IsWeightedHomogeneous steenrodWeight 14) : f ∈ decomposableIdeal :=
  mem_decomposableIdeal_of_isWeightedHomogeneous hf
    (two_pow_sub_one_ne_of_between (a := 3) (by decide) (by decide))

/-- Mod-$2$ cobordism polynomial generators $b_0 = 1$, $b_{k+1} = X_k$. -/
noncomputable def cobordismGen : ℕ → MvPolynomial ℕ (ZMod 2)
  | 0 => 1
  | k + 1 => MvPolynomial.X k

/-- Degree-$0$ normalization $b_0 = 1$ of the cobordism polynomial generators. -/
@[simp, grind =] lemma cobordismGen_zero : cobordismGen 0 = 1 := rfl

/-- Identification of positive cobordism polynomial generators $b_{k+1} = X_k$. -/
lemma cobordismGen_succ (k : ℕ) : cobordismGen (k + 1) = MvPolynomial.X k := rfl

/-- Generator map of $p_*$: sending $X_k = b_{k+1}$ to $\xi_m^2$ if $k + 2 = 2^m$, else $0$. -/
noncomputable def thomOrientationGen (k : ℕ) : SteenrodHomology :=
  if 2 ^ Nat.log 2 (k + 2) = k + 2 then xi (Nat.log 2 (k + 2)) ^ 2 else 0

/-- Definitional expansion of `thomOrientationGen`. -/
lemma thomOrientationGen_def (k : ℕ) : thomOrientationGen k =
      if 2 ^ Nat.log 2 (k + 2) = k + 2 then xi (Nat.log 2 (k + 2)) ^ 2 else 0 := rfl

/-- Evaluation of `thomOrientationGen` at $k = 0$: $p_*(b_1) = \xi_1^2$. -/
@[simp, grind =] lemma thomOrientationGen_zero : thomOrientationGen 0 = xi 1 ^ 2 := by
  rw [thomOrientationGen_def, ite_eq_left (by decide), show Nat.log 2 2 = 1 by decide]

/-- Evaluation of `thomOrientationGen` at $k = 1$: $p_*(b_2) = 0$. -/
@[simp, grind =] lemma thomOrientationGen_one : thomOrientationGen 1 = 0 := by
  rw [thomOrientationGen_def, ite_eq_right (by decide)]

/-- **Thom orientation homomorphism** $p_* \colon b_{2^m - 1} \mapsto \xi_m^2$, else $0$. -/
noncomputable def thomOrientationHom : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] SteenrodHomology :=
  MvPolynomial.aeval thomOrientationGen

/-- Definitional expansion of `thomOrientationHom`. -/
lemma thomOrientationHom_def : thomOrientationHom = MvPolynomial.aeval thomOrientationGen := rfl

/-- Action of `thomOrientationHom` on a polynomial generator $X_k$. -/
@[simp, grind =] lemma thomOrientationHom_X (k : ℕ) :
    thomOrientationHom (MvPolynomial.X k) = thomOrientationGen k := MvPolynomial.aeval_X _ k

/-- Action of `thomOrientationHom` on a scalar constant $a \in \mathbb{F}_2$. -/
@[grind =] lemma thomOrientationHom_C (a : ZMod 2) :
    thomOrientationHom (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.aeval_C _ a

/-- For every $m \ge 1$, the Thom orientation homomorphism sends $b_{2^m - 1}$ to $\xi_m^2$. -/
theorem thomOrientationHom_cobordismGen_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    thomOrientationHom (cobordismGen (2 ^ m - 1)) = xi m ^ 2 := by
  have h2m : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  rw [show 2 ^ m - 1 = (2 ^ m - 2) + 1 by omega, cobordismGen_succ, thomOrientationHom_X,
    thomOrientationGen_def, show (2 ^ m - 2) + 2 = 2 ^ m by omega, Nat.log_pow (by decide)]
  simp

/-- For every $n \ge 1$ not of the form $2^m - 1$, $p_*(b_n) = 0$. -/
theorem thomOrientationHom_cobordismGen_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n)
    (hne : ∀ m, 2 ^ m - 1 ≠ n) :
    thomOrientationHom (cobordismGen n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cobordismGen_succ, thomOrientationHom_X, thomOrientationGen_def]
  have hnot : 2 ^ Nat.log 2 (k + 2) ≠ k + 2 := fun heq ↦ hne (Nat.log 2 (k + 2)) (by omega)
  simp [hnot]

/-- Every generator image `thomOrientationGen k` lies in `decomposableIdeal`. -/
@[simp] lemma thomOrientationGen_mem_decomposableIdeal (k : ℕ) :
    thomOrientationGen k ∈ decomposableIdeal := by
  rw [thomOrientationGen_def]; split_ifs with h
  · exact Ideal.pow_mem_pow (xi_mem_augmentationIdeal (Nat.le_log_of_pow_le (by decide)
      (by omega))) 2
  · exact zero_mem _

/-- For every $f \in \mathbb{F}_2[b_1, b_2, \dots]$, $p_*(f) - \epsilon(f) \in I^2$. -/
theorem thomOrientationHom_sub_C_constantCoeff_mem_decomposableIdeal (f : MvPolynomial ℕ (ZMod 2)) :
    thomOrientationHom f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ decomposableIdeal := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [thomOrientationHom_C, MvPolynomial.constantCoeff_C, sub_self]; exact zero_mem _
  | add p q hp hq =>
    convert Ideal.add_mem decomposableIdeal hp hq using 1; simp only [map_add]; ring
  | mul_X p k _ =>
    simpa [thomOrientationHom_X] using
      Ideal.mul_mem_left _ (thomOrientationHom p) (thomOrientationGen_mem_decomposableIdeal k)

/-- Whenever $\epsilon(f) = 0$, the Thom orientation image $p_*(f)$ lies in $I^2$. -/
theorem thomOrientationHom_mem_decomposableIdeal_of_constantCoeff_eq_zero
    {f : MvPolynomial ℕ (ZMod 2)} (hf : MvPolynomial.constantCoeff f = 0) :
    thomOrientationHom f ∈ decomposableIdeal := by
  have h := thomOrientationHom_sub_C_constantCoeff_mem_decomposableIdeal f
  rwa [hf, map_zero, sub_zero] at h

/-- Positive-degree $w$-weighted homogeneous polynomials map under $p_*$ into $I^2$. -/
theorem thomOrientationHom_mem_decomposableIdeal_of_isWeightedHomogeneous {w : ℕ → ℕ}
    {f : MvPolynomial ℕ (ZMod 2)} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) (hd : 1 ≤ d) :
    thomOrientationHom f ∈ decomposableIdeal :=
  thomOrientationHom_mem_decomposableIdeal_of_constantCoeff_eq_zero
    (constantCoeff_eq_zero_of_isWeightedHomogeneous hf hd)

/-- **Partial-derivative criterion**: $\epsilon(\partial_k f) = 0$ for every $f \in I^2$. -/
theorem constantCoeff_pderiv_eq_zero_of_mem_decomposableIdeal (k : ℕ) {f : SteenrodHomology}
    (hf : f ∈ decomposableIdeal) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv k f) = 0 := by
  rw [decomposableIdeal_def, sq] at hf
  refine Submodule.smul_induction_on hf (fun p hp q hq ↦ ?_) (fun _ _ hx hy ↦ ?_)
  · rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    rw [mem_augmentationIdeal_iff] at hp hq; rw [hp, hq, zero_mul, zero_mul, add_zero]
  · rw [map_add, map_add, hx, hy, add_zero]

/-- **Indecomposability of Milnor generators**: $\xi_i \notin I^2$ for all $i \ge 1$. -/
theorem xi_not_mem_decomposableIdeal {i : ℕ} (hi : 1 ≤ i) : xi i ∉ decomposableIdeal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; intro hmem
  have h0 := constantCoeff_pderiv_eq_zero_of_mem_decomposableIdeal k hmem
  rw [xi_succ, MvPolynomial.pderiv_X_self, map_one] at h0; exact one_ne_zero h0

/-- **Indecomposability of Milnor conjugates**: $\overline{\xi}_i \notin I^2$ for all $i \ge 1$. -/
theorem xiBar_not_mem_decomposableIdeal {i : ℕ} (hi : 1 ≤ i) : xiBar i ∉ decomposableIdeal :=
  fun h ↦ xi_not_mem_decomposableIdeal hi <|
    sub_sub_cancel (xiBar i) (xi i) ▸ Ideal.sub_mem _ h (xiBar_sub_xi_mem_decomposableIdeal i)

end SteenrodHomology

end AlgebraicTopology
