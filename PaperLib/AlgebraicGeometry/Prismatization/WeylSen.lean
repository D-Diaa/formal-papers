module

public import PaperLib.RingTheory.DividedPowerAlgebra.HopfAlgebra
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sen Operators, Graded Weyl Modules, and Fibre Comparison

This module develops the algebraic infrastructure of Sen operators on $B\mathbb{G}_m^{\sharp}$ and
graded Weyl modules on $(\mathbb{Z}_p^{\mathcal{N}})_{t=0}$:

1. **Sen modules and Breuil–Kisin twists (`SenModule`)**: an $R$-module equipped with a Sen
   endomorphism $\Theta$, the $p$-adic local nilpotence condition
   `SenModule.IsLocallyNilpotentModP` on $\Theta^p - \Theta$ modulo $p$, Breuil–Kisin twists
   `SenModule.twist`, twist-invariance for prime $p$, and rank-one twists `SenModule.trivialTwist`.
2. **Iterated divided-power Leibniz–Weyl equivalence and divided-power coactions**: over any
   commutative ring $R$, $D u - u D = 1$ in $\mathrm{End}_R(M)$ is equivalent
   (`weyl_iff_leibniz_pow`) to the iterated Leibniz identity, bridges to single-variable
   `IsWeylPair` and `WeylAlgebra R Unit`, and locally nilpotent $D$ induces a counital,
   coassociative divided-power coaction `dpCoaction` of `DividedPowerAlgebra R R` on $M$.
3. **Graded Weyl modules (`FilteredWeylModule`)**: $\mathbb{Z}$-graded $R$-modules with operators
   $u_i, D_i$ satisfying $D_{i+1} u_i - u_{i-1} D_i = \mathrm{id}$, direct-sum `WeylAlgebra R Unit`
   action and Euler shifts, degree shifts `twist`, Sen operators $\Theta_i = u_{i-1} D_i - i$,
   associated graded scalar action $-i$, inductive Sen invertibility
   (`bijective_senOp_of_lowerBound`), Sen operator uniqueness
   (`injective_senOp_add_intCast_of_lowerBound`, `eq_zero_of_comm_D_of_mem_range_uIn`,
   `eq_senOp_of_comm_D_of_graded_eq`), the $3 \times 3$ fibre comparison
   (`bijective_kerDToGraded_of_bijective_senOp_neg_one`, `kerSenNegOneEquiv`,
   `cokerSenNegOneEquiv`), and sharp `[Nontrivial]` polynomial witnesses.

## Main declarations

- `AlgebraicGeometry.SenModule`, `AlgebraicGeometry.SenModule.IsLocallyNilpotentModP`,
  `AlgebraicGeometry.SenModule.twist`, `AlgebraicGeometry.SenModule.trivialTwist`,
  `AlgebraicGeometry.SenModule.IsLocallyNilpotentModP.twist`
- `AlgebraicGeometry.weyl_iff_leibniz_pow`, `AlgebraicGeometry.weyl_iff_isWeylPair_unit`,
  `AlgebraicGeometry.weylAlgebraUnitHom`, `AlgebraicGeometry.dpCoaction`,
  `AlgebraicGeometry.dpCoaction_counital`, `AlgebraicGeometry.dpCoaction_coassoc`
- `AlgebraicGeometry.FilteredWeylModule`, `AlgebraicGeometry.FilteredWeylModule.totalModule`,
  `AlgebraicGeometry.FilteredWeylModule.totalU`, `AlgebraicGeometry.FilteredWeylModule.totalD`,
  `AlgebraicGeometry.FilteredWeylModule.isWeylPair_total`,
  `AlgebraicGeometry.FilteredWeylModule.weylAlgebraHom`,
  `AlgebraicGeometry.FilteredWeylModule.twist`, `AlgebraicGeometry.FilteredWeylModule.senOp`,
  `AlgebraicGeometry.FilteredWeylModule.gradedPiece`,
  `AlgebraicGeometry.FilteredWeylModule.gradedSenOp`,
  `AlgebraicGeometry.FilteredWeylModule.bijective_senOp_of_lowerBound`,
  `AlgebraicGeometry.FilteredWeylModule.injective_senOp_add_intCast_of_lowerBound`,
  `AlgebraicGeometry.FilteredWeylModule.eq_zero_of_comm_D_of_mem_range_uIn`,
  `AlgebraicGeometry.FilteredWeylModule.eq_senOp_of_comm_D_of_graded_eq`,
  `AlgebraicGeometry.FilteredWeylModule.kerDToGraded`,
  `AlgebraicGeometry.FilteredWeylModule.bijective_kerDToGraded_of_bijective_senOp_neg_one`,
  `AlgebraicGeometry.FilteredWeylModule.kerSenNegOneEquiv`,
  `AlgebraicGeometry.FilteredWeylModule.cokerSenNegOneEquiv`,
  `AlgebraicGeometry.FilteredWeylModule.polyModule`
-/

@[expose] public section

universe u v

open scoped DirectSum Pointwise TensorProduct

namespace AlgebraicGeometry

/-! ### 1. Sen Modules and Breuil–Kisin Twists -/

/-- An $R$-module equipped with an $R$-linear Sen endomorphism $\Theta$. -/
structure SenModule (R : Type u) [CommRing R] where
  /-- Underlying carrier type of the Sen module. -/
  carrier : Type v
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- $R$-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- The Sen endomorphism $\Theta \in \mathrm{End}_R(\mathrm{carrier})$. -/
  senOp : carrier →ₗ[R] carrier

attribute [instance] SenModule.addCommGroup SenModule.module

namespace SenModule

section Basic

variable {R : Type u} [CommRing R]

/-- A Sen module `M` has locally nilpotent $\Theta^p - \Theta$ modulo $p$ if every $x \in M$ is
sent into $p M$ by some iterate of $\Theta^p - \Theta$. -/
def IsLocallyNilpotentModP (p : ℕ) (M : SenModule R) : Prop :=
  ∀ x : M.carrier, ∃ n : ℕ,
    ((M.senOp ^ p - M.senOp) ^ n) x ∈ (p : R) • (⊤ : Submodule R M.carrier)

/-- Definitional unfolding of `SenModule.IsLocallyNilpotentModP`. -/
theorem isLocallyNilpotentModP_def (p : ℕ) (M : SenModule R) :
    M.IsLocallyNilpotentModP p =
      ∀ x : M.carrier, ∃ n : ℕ,
        ((M.senOp ^ p - M.senOp) ^ n) x ∈ (p : R) • (⊤ : Submodule R M.carrier) :=
  rfl

/-- Unfolding characterization of `SenModule.IsLocallyNilpotentModP`. -/
@[grind =]
theorem isLocallyNilpotentModP_iff (p : ℕ) (M : SenModule R) :
    M.IsLocallyNilpotentModP p ↔
      ∀ x : M.carrier, ∃ n : ℕ,
        ((M.senOp ^ p - M.senOp) ^ n) x ∈ (p : R) • (⊤ : Submodule R M.carrier) :=
  Iff.rfl

/-- Breuil–Kisin twist `M.twist n` ($M\{n\}$), replacing $\Theta$ with
$\Theta + n \cdot \mathrm{id}$. -/
def twist (M : SenModule R) (n : ℤ) : SenModule R where
  carrier := M.carrier
  senOp := M.senOp + (n : R) • LinearMap.id

/-- Definitional formula for `(M.twist n).senOp`. -/
theorem twist_senOp_def (M : SenModule R) (n : ℤ) :
    (M.twist n).senOp = M.senOp + (n : R) • LinearMap.id :=
  rfl

@[grind =]
theorem twist_carrier (M : SenModule R) (n : ℤ) : (M.twist n).carrier = M.carrier :=
  rfl

@[simp, grind =]
theorem twist_senOp_apply (M : SenModule R) (n : ℤ) (x : M.carrier) :
    (M.twist n).senOp x = M.senOp x + (n : R) • x :=
  rfl

@[simp, grind =]
theorem twist_zero_senOp (M : SenModule R) : (M.twist 0).senOp = M.senOp := by
  ext x; simp [twist]

@[simp, grind =]
theorem twist_twist_senOp (M : SenModule R) (m n : ℤ) :
    ((M.twist m).twist n).senOp = (M.twist (m + n)).senOp := by
  ext x; simp [twist, add_smul, add_assoc]

variable (R) in
/-- Rank-one trivial twist Sen module $\mathcal{O}\{n\}$ over `R` with
$\Theta = n \cdot \mathrm{id}$. -/
def trivialTwist (n : ℤ) : SenModule R where
  carrier := R
  senOp := (n : R) • LinearMap.id

/-- Definitional formula for `(trivialTwist R n).senOp`. -/
theorem trivialTwist_senOp_def (n : ℤ) :
    (trivialTwist R n).senOp = (n : R) • (LinearMap.id : R →ₗ[R] R) :=
  rfl

@[simp, grind =]
theorem trivialTwist_senOp_apply (n : ℤ) (r : R) :
    (trivialTwist R n).senOp r = (n : R) * r := by
  change ((n : R) • (LinearMap.id : R →ₗ[R] R)) r = (n : R) * r
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

private theorem int_pow_p_sub_self_dvd (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (p : ℤ) ∣ n ^ p - n := by
  have hcast : ((n ^ p - n : ℤ) : ZMod p) = 0 := by push_cast; rw [ZMod.pow_card, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ p - n) p).mp hcast

private theorem senOp_add_smul_pow_p_sub (p : ℕ) [hp : Fact p.Prime] {M : SenModule R}
    (f : Module.End R M.carrier) (n : ℤ) :
    ∃ g : Module.End R M.carrier,
      (f + (n : R) • (1 : Module.End R M.carrier)) ^ p -
        (f + (n : R) • (1 : Module.End R M.carrier)) =
      (f ^ p - f) + (p : R) • g := by
  have hcomm : Commute f ((n : R) • (1 : Module.End R M.carrier)) :=
    (Commute.one_right f).smul_right (n : R)
  rw [hcomm.add_pow]
  have hp_pos : 0 < p := hp.out.pos
  have hsplit :
      (∑ k ∈ Finset.range (p + 1),
          f ^ k * ((n : R) • (1 : Module.End R M.carrier)) ^ (p - k) *
            (p.choose k : Module.End R M.carrier)) =
        f ^ p + ((n : R) ^ p) • (1 : Module.End R M.carrier) +
          ∑ k ∈ Finset.Ico 1 p,
            f ^ k * ((n : R) • (1 : Module.End R M.carrier)) ^ (p - k) *
              (p.choose k : Module.End R M.carrier) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, smul_pow, one_pow]
    abel
  obtain ⟨q, hq⟩ := int_pow_p_sub_self_dvd p n
  have hfermat : ((n : R) ^ p - (n : R)) = (p : R) * (q : R) := by
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := R)) hq
  have hmid :
      (∑ k ∈ Finset.Ico 1 p,
          f ^ k * ((n : R) • (1 : Module.End R M.carrier)) ^ (p - k) *
            (p.choose k : Module.End R M.carrier)) =
        (p : R) • ∑ k ∈ Finset.Ico 1 p,
          ((p.choose k / p : ℕ) : R) •
            (f ^ k * ((n : R) • (1 : Module.End R M.carrier)) ^ (p - k)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have hmul_div : p * (p.choose k / p) = p.choose k :=
      Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp.out (by omega) hkp)
    rw [smul_smul, ← Nat.cast_mul, hmul_div, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      (Nat.cast_commute (p.choose k) _).eq]
  refine ⟨(q : R) • (1 : Module.End R M.carrier) +
    ∑ k ∈ Finset.Ico 1 p,
      ((p.choose k / p : ℕ) : R) •
        (f ^ k * ((n : R) • (1 : Module.End R M.carrier)) ^ (p - k)), ?_⟩
  rw [hsplit, hmid, smul_add, smul_smul, ← hfermat, sub_smul]
  abel

private theorem add_p_smul_pow_mem {p : ℕ} {M : SenModule R}
    (A B : Module.End R M.carrier) :
    ∀ k : ℕ, ∃ C : Module.End R M.carrier, (A + (p : R) • B) ^ k = A ^ k + (p : R) • C
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨C, hC⟩ := add_p_smul_pow_mem A B k
    refine ⟨C * A + A ^ k * B + (p : R) • (C * B), ?_⟩
    rw [pow_succ, hC, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, pow_succ]
    simp only [smul_add, smul_smul]
    abel

/-- For any prime $p$ (`[Fact p.Prime]`), local nilpotence of $\Theta^p - \Theta$ modulo $p$ is
preserved by every Breuil–Kisin twist `M.twist n`. -/
theorem IsLocallyNilpotentModP.twist {p : ℕ} [Fact p.Prime] {M : SenModule R}
    (hM : M.IsLocallyNilpotentModP p) (n : ℤ) :
    (M.twist n).IsLocallyNilpotentModP p := by
  intro (x : M.carrier)
  obtain ⟨k, hk⟩ := hM x
  obtain ⟨g, hg⟩ := senOp_add_smul_pow_p_sub p M.senOp n
  obtain ⟨C, hC⟩ := add_p_smul_pow_mem (p := p) (M := M) (M.senOp ^ p - M.senOp) g k
  refine ⟨k, ?_⟩
  change (((M.senOp + (n : R) • (1 : Module.End R M.carrier)) ^ p -
      (M.senOp + (n : R) • (1 : Module.End R M.carrier))) ^ k) x ∈
    (p : R) • (⊤ : Submodule R M.carrier)
  rw [hg, hC, LinearMap.add_apply, LinearMap.smul_apply]
  exact Submodule.add_mem _ hk
    (Submodule.smul_mem_pointwise_smul (C x) (p : R) (⊤ : Submodule R M.carrier) trivial)

/-- For any prime $p$ (`[Fact p.Prime]`) and integer $n$, the rank-one Breuil–Kisin twist module
`trivialTwist R n` satisfies `IsLocallyNilpotentModP p`. -/
theorem isLocallyNilpotentModP_trivialTwist (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (trivialTwist R n).IsLocallyNilpotentModP p := by
  intro x
  refine ⟨1, ?_⟩
  obtain ⟨q, hq⟩ := int_pow_p_sub_self_dvd p n
  have hfermat : ((n : R) ^ p - (n : R)) = (p : R) * (q : R) := by
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := R)) hq
  let f : Module.End R R := (n : R) • LinearMap.id
  have hf : ∀ r : R, f r = (n : R) * r := fun r ↦ smul_eq_mul (n : R) r
  have hpow : ∀ (k : ℕ) (r : R), (f ^ k) r = (n : R) ^ k * r := by
    intro k r
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self, pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hf, pow_succ', mul_assoc]
  have hmem : ∀ y : R, ((f ^ p - f) ^ 1) y ∈ (p : R) • (⊤ : Submodule R R) := fun y ↦ by
    rw [pow_one, LinearMap.sub_apply, hpow p y, hf, ← sub_mul, hfermat, mul_assoc]
    exact Submodule.smul_mem_pointwise_smul ((q : R) * y) (p : R) (⊤ : Submodule R R) trivial
  exact hmem x

/-- Over $\mathbb{Q}$, `trivialTwist ℚ 1` is a nontrivial witness to
`IsLocallyNilpotentModP 2`. -/
theorem isLocallyNilpotentModP_trivialTwist_rat :
    (trivialTwist ℚ 1).IsLocallyNilpotentModP 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isLocallyNilpotentModP_trivialTwist 2 1

/-- Over `ZMod p` for any prime `p`, the polynomial module `(ZMod p)[X]` with Sen operator given by
multiplication by `X` fails `IsLocallyNilpotentModP p`. -/
theorem not_isLocallyNilpotentModP_mulX_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ ({ carrier := Polynomial (ZMod p),
         senOp := LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p)) } :
        SenModule (ZMod p)).IsLocallyNilpotentModP p := by
  intro h
  obtain ⟨n, hn⟩ := h (1 : Polynomial (ZMod p))
  rw [ZMod.natCast_self p, zero_smul] at hn
  change (((LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p)) ^ p -
      LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p))) ^ n)
      (1 : Polynomial (ZMod p))) ∈ (⊥ : Submodule (ZMod p) (Polynomial (ZMod p))) at hn
  rw [Submodule.mem_bot] at hn
  have hmul : ∀ (m : ℕ) (q : Polynomial (ZMod p)),
      (LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p)) ^ m) q =
        Polynomial.X ^ m * q := by
    intro m q
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, ihm, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
  have hpow : ∀ k : ℕ,
      (((LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p)) ^ p -
          LinearMap.mulLeft (ZMod p) (Polynomial.X : Polynomial (ZMod p))) ^ k)
        (1 : Polynomial (ZMod p))) = (Polynomial.X ^ p - Polynomial.X) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, hmul p,
        LinearMap.mulLeft_apply, ← sub_mul, pow_succ']
  rw [hpow n] at hn
  have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff p) h0
    have hp1 : 1 ≠ p := Nat.ne_of_lt hp.out.one_lt
    simp [Polynomial.coeff_X, hp1] at hc
  exact pow_ne_zero n hne hn

end Basic

end SenModule

/-! ### 2. Iterated Divided-Power Leibniz–Weyl Equivalence and Divided-Power Coactions -/

section WeylLeibniz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$, two endomorphisms $u, D \in \mathrm{End}_R(M)$ satisfy
$D u - u D = 1$ if and only if they form a single-variable Weyl pair indexed by `Unit`. -/
theorem weyl_iff_isWeylPair_unit (u D : Module.End R M) :
    D * u - u * D = 1 ↔ IsWeylPair (fun _ : Unit ↦ u) (fun _ : Unit ↦ D) := by
  rw [isWeylPair_iff]
  exact ⟨fun h ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ eq_add_of_sub_eq' h⟩,
    fun h ↦ sub_eq_of_eq_add' (h.2.2.2 ())⟩

/-- Canonical $R$-algebra homomorphism `WeylAlgebra R Unit →ₐ[R] Module.End R M` associated to a
pair $u, D \in \mathrm{End}_R(M)$ with $D u - u D = 1$. -/
def weylAlgebraUnitHom (u D : Module.End R M) (h : D * u - u * D = 1) :
    WeylAlgebra R Unit →ₐ[R] Module.End R M :=
  WeylAlgebra.lift R ⟨(fun _ ↦ u, fun _ ↦ D), (weyl_iff_isWeylPair_unit u D).mp h⟩

@[simp, grind =]
theorem weylAlgebraUnitHom_X (u D : Module.End R M) (h : D * u - u * D = 1) :
    weylAlgebraUnitHom u D h (WeylAlgebra.X R ()) = u :=
  WeylAlgebra.lift_X _ ()

@[simp, grind =]
theorem weylAlgebraUnitHom_D (u D : Module.End R M) (h : D * u - u * D = 1) :
    weylAlgebraUnitHom u D h (WeylAlgebra.D R ()) = D :=
  WeylAlgebra.lift_D _ ()

@[simp, grind =]
theorem weylAlgebraUnitHom_eulerOp (u D : Module.End R M) (h : D * u - u * D = 1) :
    weylAlgebraUnitHom u D h (WeylAlgebra.eulerOp R ()) = u * D := by
  rw [WeylAlgebra.eulerOp_def, map_mul, weylAlgebraUnitHom_X, weylAlgebraUnitHom_D]

/-- Euler shift identities for a single-variable Weyl pair $D u - u D = 1$:
$(u D) u^m = u^m (u D + m)$ and $(u D) D^m = D^m (u D - m)$. -/
theorem euler_shift_of_weyl {u D : Module.End R M} (h : D * u - u * D = 1) (m : ℕ) :
    (u * D) * u ^ m = u ^ m * (u * D + (m : Module.End R M)) ∧
      (u * D) * D ^ m = D ^ m * (u * D - (m : Module.End R M)) :=
  have hwp := (weyl_iff_isWeylPair_unit u D).mp h
  ⟨hwp.euler_mul_x_pow () m, hwp.euler_mul_d_pow () m⟩

private theorem weyl_pow_leibniz_end {u D : Module.End R M} (h : D * u - u * D = 1) :
    ∀ n m : ℕ,
      D ^ n * u ^ m =
        ∑ k ∈ Finset.range (min n m + 1),
          (Nat.choose n k * Nat.descFactorial m k : R) • (u ^ (m - k) * D ^ (n - k)) := by
  have hwp := (weyl_iff_isWeylPair_unit u D).mp h
  intro n
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    have hD_step : ∀ r : ℕ, D * u ^ r = u ^ r * D + (r : R) • u ^ (r - 1) := fun r ↦ by
      simpa only [← Nat.cast_smul_eq_nsmul R] using hwp.d_mul_x_pow_self () r
    have hsum_step :
        D ^ (n + 1) * u ^ m =
          (∑ k ∈ Finset.range (min n m + 1),
              (Nat.choose n k * Nat.descFactorial m k : R) • (u ^ (m - k) * D ^ (n + 1 - k))) +
            ∑ k ∈ Finset.range (min n m + 1),
              (Nat.choose n k * Nat.descFactorial m (k + 1) : R) •
                (u ^ (m - (k + 1)) * D ^ (n - k)) := by
      rw [pow_succ', mul_assoc, ih m, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (min_le_left n m)
      rw [mul_smul_comm, ← mul_assoc, hD_step (m - k), add_mul, smul_add, mul_assoc,
        ← pow_succ', smul_mul_assoc, smul_smul, Nat.sub_sub, Nat.succ_sub hkn]
      congr 1
      rw [Nat.descFactorial_succ, Nat.cast_mul]; ring_nf
    rw [hsum_step]
    let N := min (n + 1) m
    have h1 :
        (∑ k ∈ Finset.range (min n m + 1),
            (Nat.choose n k * Nat.descFactorial m k : R) • (u ^ (m - k) * D ^ (n + 1 - k))) =
          ∑ k ∈ Finset.range (N + 1),
            (Nat.choose n k * Nat.descFactorial m k : R) • (u ^ (m - k) * D ^ (n + 1 - k)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rcases (by omega : n < k ∨ m < k) with hnk | hmk
      · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul, zero_smul]
      · rw [Nat.descFactorial_of_lt hmk, Nat.cast_zero, mul_zero, zero_smul]
    have h2 :
        (∑ k ∈ Finset.range (min n m + 1),
            (Nat.choose n k * Nat.descFactorial m (k + 1) : R) •
              (u ^ (m - (k + 1)) * D ^ (n - k))) =
          ∑ k ∈ Finset.range (N + 1),
            (((if k = 0 then 0 else n.choose (k - 1)) : ℕ) * Nat.descFactorial m k : R) •
              (u ^ (m - k) * D ^ (n + 1 - k)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      have hshift :
          (∑ k ∈ Finset.range N,
              (Nat.choose n k * Nat.descFactorial m (k + 1) : R) •
                (u ^ (m - (k + 1)) * D ^ (n - k))) =
            ∑ k ∈ Finset.range (min n m + 1),
              (Nat.choose n k * Nat.descFactorial m (k + 1) : R) •
                (u ^ (m - (k + 1)) * D ^ (n - k)) := by
        symm
        rcases le_or_gt (min n m + 1) N with hle | hgt
        · refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot ↦ ?_
          rw [Finset.mem_range] at hk hnot
          rcases (by omega : n < k ∨ m < k + 1) with h1' | h2'
          · rw [Nat.choose_eq_zero_of_lt h1', Nat.cast_zero, zero_mul, zero_smul]
          · rw [Nat.descFactorial_of_lt h2', Nat.cast_zero, mul_zero, zero_smul]
        · rw [show N = min n m by omega, Finset.sum_range_succ,
            show min n m = m from min_eq_right (by omega),
            Nat.descFactorial_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero, zero_smul,
            add_zero]
      rw [← hshift]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.add_sub_add_right]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, ← add_mul]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add, add_comm ((n.choose k : ℕ) : R)]

/-- **Iterated divided-power Leibniz–Weyl equivalence**: over any commutative ring $R$ and
$R$-module $M$, endomorphisms $u, D \in \mathrm{End}_R(M)$ satisfy $D u - u D = 1$ if and only if
for all $n, m \in \mathbb{N}$ and $x \in M$,
$$D^n(u^m(x)) = \sum_{k=0}^{\min(n, m)} \binom{n}{k} m^{\underline{k}} \, u^{m-k}(D^{n-k}(x)).$$ -/
theorem weyl_iff_leibniz_pow (u D : Module.End R M) :
    D * u - u * D = 1 ↔
      ∀ (n m : ℕ) (x : M),
        (D ^ n) ((u ^ m) x) =
          ∑ k ∈ Finset.range (min n m + 1),
            (Nat.choose n k * Nat.descFactorial m k : R) • ((u ^ (m - k)) ((D ^ (n - k)) x)) := by
  constructor
  · intro h n m x
    simpa [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] using
      DFunLike.congr_fun (weyl_pow_leibniz_end h n m) x
  · intro h
    ext x
    have h11 := h 1 1 x
    rw [show Finset.range (min 1 1 + 1) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at h11
    simp only [pow_one, Nat.choose_zero_right, Nat.descFactorial_zero, Nat.cast_one, mul_one,
      Nat.sub_zero, one_smul, Nat.choose_self, Nat.descFactorial_one, Nat.sub_self, pow_zero,
      one_apply_eq_self] at h11
    simpa [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] using
      sub_eq_of_eq_add' h11

end WeylLeibniz

section DividedPowerCoaction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem pow_apply_eq_zero_of_le (D : Module.End R M) (x : M) {A B : ℕ}
    (hA : (D ^ A) x = 0) (hAB : A ≤ B) : (D ^ B) x = 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAB
  rw [hd, add_comm, pow_add, mul_apply_eq_comp, hA, map_zero]

private theorem dpCoaction_sum_eq (D : Module.End R M) (x : M) {N₁ N₂ : ℕ}
    (h₁ : (D ^ N₁) x = 0) (h₂ : (D ^ N₂) x = 0) :
    (∑ k ∈ Finset.range N₁, (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R)) =
      ∑ k ∈ Finset.range N₂, (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R) := by
  have hle : ∀ {A B : ℕ}, A ≤ B → (D ^ A) x = 0 →
      (∑ k ∈ Finset.range A, (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R)) =
        ∑ k ∈ Finset.range B, (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R) := by
    intro A B hAB hA
    refine Finset.sum_subset (Finset.range_mono hAB) fun k _ hnot ↦ ?_
    rw [pow_apply_eq_zero_of_le D x hA (not_lt.mp (Finset.mem_range.not.mp hnot)),
      TensorProduct.zero_tmul]
  rcases le_total N₁ N₂ with h | h
  · exact hle h h₁
  · exact (hle h h₂).symm

/-- Canonical divided-power coaction $M \to M \otimes_R \Gamma_R(R)$ associated to a locally
nilpotent endomorphism $D \in \mathrm{End}_R(M)$, sending
$x \mapsto \sum_{k=0}^{N-1} D^k(x) \otimes \gamma_k(1)$ for any $N$ with $D^N(x) = 0$. -/
noncomputable def dpCoaction (D : Module.End R M) (hD : ∀ x : M, ∃ N : ℕ, (D ^ N) x = 0) :
    M →ₗ[R] M ⊗[R] DividedPowerAlgebra R R where
  toFun x :=
    ∑ k ∈ Finset.range (Classical.choose (hD x)),
      (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R)
  map_add' x y := by
    let Nx := Classical.choose (hD x)
    let Ny := Classical.choose (hD y)
    let Nxy := Classical.choose (hD (x + y))
    let N := max (max Nx Ny) Nxy
    have hNx' : (D ^ N) x = 0 := pow_apply_eq_zero_of_le D x (Classical.choose_spec (hD x))
      (le_trans (le_max_left _ _) (le_max_left _ _))
    have hNy' : (D ^ N) y = 0 := pow_apply_eq_zero_of_le D y (Classical.choose_spec (hD y))
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have hNxy' : (D ^ N) (x + y) = 0 := by rw [map_add, hNx', hNy', add_zero]
    rw [dpCoaction_sum_eq D (x + y) (Classical.choose_spec (hD (x + y))) hNxy',
      dpCoaction_sum_eq D x (Classical.choose_spec (hD x)) hNx',
      dpCoaction_sum_eq D y (Classical.choose_spec (hD y)) hNy', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_add, TensorProduct.add_tmul]
  map_smul' r x := by
    have hNx_rx : (D ^ Classical.choose (hD x)) (r • x) = 0 := by
      rw [map_smul, Classical.choose_spec (hD x), smul_zero]
    rw [dpCoaction_sum_eq D (r • x) (Classical.choose_spec (hD (r • x))) hNx_rx,
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, TensorProduct.smul_tmul']

/-- Evaluation of `dpCoaction D hD` at `x` using any nilpotence exponent `N` with `(D ^ N) x = 0`.
-/
theorem dpCoaction_apply_eq_sum (D : Module.End R M) (hD : ∀ x : M, ∃ N : ℕ, (D ^ N) x = 0)
    (x : M) {N : ℕ} (hN : (D ^ N) x = 0) :
    dpCoaction D hD x =
      ∑ k ∈ Finset.range N, (D ^ k) x ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R) :=
  dpCoaction_sum_eq D x (Classical.choose_spec (hD x)) hN

/-- **Counitality** of `dpCoaction`: composing with `id ⊗ ε` recovers the identity on `M`. -/
theorem dpCoaction_counital (D : Module.End R M) (hD : ∀ x : M, ∃ N : ℕ, (D ^ N) x = 0) :
    (TensorProduct.rid R M).toLinearMap.comp
      ((LinearMap.lTensor M (Coalgebra.counit (R := R) (A := DividedPowerAlgebra R R))).comp
        (dpCoaction D hD)) = LinearMap.id := by
  ext x
  obtain ⟨N, hN⟩ := hD x
  have hN1 : (D ^ (N + 1)) x = 0 := pow_apply_eq_zero_of_le D x hN (Nat.le_succ N)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    dpCoaction_apply_eq_sum D hD x hN1, map_sum, LinearMap.lTensor_tmul,
    DividedPowerAlgebra.counit_dp]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0

/-- **Coassociativity** of `dpCoaction`: `(id ⊗ Δ) ∘ ρ = α ∘ (ρ ⊗ id) ∘ ρ` on `M`. -/
theorem dpCoaction_coassoc (D : Module.End R M) (hD : ∀ x : M, ∃ N : ℕ, (D ^ N) x = 0) :
    (LinearMap.lTensor M (Coalgebra.comul (R := R) (A := DividedPowerAlgebra R R))).comp
        (dpCoaction D hD) =
      (TensorProduct.assoc R M (DividedPowerAlgebra R R) (DividedPowerAlgebra R R)).toLinearMap.comp
        ((LinearMap.rTensor (DividedPowerAlgebra R R) (dpCoaction D hD)).comp
          (dpCoaction D hD)) := by
  ext x
  obtain ⟨N, hN⟩ := hD x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dpCoaction_apply_eq_sum D hD x hN, map_sum,
    LinearMap.lTensor_tmul, DividedPowerAlgebra.comul_dp, TensorProduct.tmul_sum,
    LinearMap.rTensor_tmul]
  have hrhs :
      (∑ k ∈ Finset.range N,
        (TensorProduct.assoc R M (DividedPowerAlgebra R R) (DividedPowerAlgebra R R))
          (dpCoaction D hD ((D ^ k) x) ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R))) =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
        (D ^ (j + k)) x ⊗ₜ[R]
          (DividedPowerAlgebra.dp R j (1 : R) ⊗ₜ[R] DividedPowerAlgebra.dp R k (1 : R)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hNk : (D ^ (N - k)) ((D ^ k) x) = 0 := by
      have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
      rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hkN, hN]
    rw [dpCoaction_apply_eq_sum D hD ((D ^ k) x) hNk, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [TensorProduct.assoc_tmul, ← mul_apply_eq_comp, ← pow_add]
  rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.2, p.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨j, k⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hjk⟩
    have hnN : n < N := Finset.mem_range.mp hn
    have hsum : j + k = n := Finset.mem_antidiagonal.mp hjk
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩
  · rintro ⟨n₁, ⟨j₁, k₁⟩⟩ hp₁ ⟨n₂, ⟨j₂, k₂⟩⟩ hp₂ heq
    have h1 : j₁ + k₁ = n₁ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).2
    have h2 : j₂ + k₂ = n₂ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).2
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain rfl : n₁ = n₂ := by omega
    rfl
  · rintro ⟨k, j⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
    have hkN : k < N := Finset.mem_range.mp hk
    have hjN : j < N - k := Finset.mem_range.mp hj
    exact ⟨⟨j + k, (j, k)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩
  · rintro ⟨n, ⟨j, k⟩⟩ hp
    have hsum : j + k = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2
    simp only [hsum]

end DividedPowerCoaction

/-! ### 3. Graded Weyl Modules, Sen Operators, Inductive Invertibility, and Fibre Comparison -/

/-- A $\mathbb{Z}$-graded Weyl module over a commutative ring $R$ (modeling quasi-coherent sheaves
on $(\mathbb{Z}_p^{\mathcal{N}})_{t=0}$): a family of $R$-modules `piece i` ($i \in \mathbb{Z}$)
with degree-raising maps $u_i : V_i \to V_{i+1}$ and degree-lowering maps $D_i : V_i \to V_{i-1}$
satisfying $D_{i+1} u_i - u_{i-1} D_i = \mathrm{id}_{V_i}$. -/
structure FilteredWeylModule (R : Type u) [CommRing R] where
  /-- Graded $R$-module piece in degree $i \in \mathbb{Z}$. -/
  piece : ℤ → Type v
  /-- Additive commutative group structure on each graded piece. -/
  [addCommGroup : ∀ i, AddCommGroup (piece i)]
  /-- $R$-module structure on each graded piece. -/
  [module : ∀ i, Module R (piece i)]
  /-- Degree-raising operator $u_i : V_i \to V_{i+1}$. -/
  u : ∀ i : ℤ, piece i →ₗ[R] piece (i + 1)
  /-- Degree-lowering operator $D_i : V_i \to V_{i-1}$. -/
  D : ∀ i : ℤ, piece i →ₗ[R] piece (i - 1)
  /-- Graded Heisenberg–Weyl relation $D_{i+1}(u_i(x)) - u_{i-1}(D_i(x)) = x$. -/
  weyl_rel : ∀ (i : ℤ) (x : piece i),
    cast (congrArg piece (add_sub_cancel_right i 1)) (D (i + 1) (u i x)) -
      cast (congrArg piece (sub_add_cancel i 1)) (u (i - 1) (D i x)) = x

attribute [instance] FilteredWeylModule.addCommGroup FilteredWeylModule.module

namespace FilteredWeylModule

section CoreAPI

variable {R : Type u} [CommRing R] (V : FilteredWeylModule.{u, v} R)

/-- Transport equivalence `V.piece i ≃ₗ[R] V.piece j` along an index equality `i = j`. -/
def pieceCast {i j : ℤ} (h : i = j) : V.piece i ≃ₗ[R] V.piece j :=
  match j, h with
  | _, rfl => LinearEquiv.refl R (V.piece i)

@[simp, grind =]
theorem pieceCast_rfl (i : ℤ) (x : V.piece i) : V.pieceCast rfl x = x := rfl

@[simp, grind =]
theorem pieceCast_eq_cast {i j : ℤ} (h : i = j) (x : V.piece i) :
    V.pieceCast h x = cast (congrArg V.piece h) x := by subst h; rfl

@[grind =]
theorem pieceCast_trans {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) (x : V.piece i) :
    V.pieceCast h₂ (V.pieceCast h₁ x) = V.pieceCast (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

/-- Degree-raising operator $u_{i-1} : V_{i-1} \to V_i$ transported along $(i - 1) + 1 = i$. -/
def uIn (i : ℤ) : V.piece (i - 1) →ₗ[R] V.piece i :=
  (V.pieceCast (sub_add_cancel i 1)).toLinearMap.comp (V.u (i - 1))

/-- Composition $u_{i-1} \circ D_i : V_i \to V_i$. -/
def uCompD (i : ℤ) : V.piece i →ₗ[R] V.piece i :=
  (V.uIn i).comp (V.D i)

/-- Composition $D_{i+1} \circ u_i : V_i \to V_i$. -/
def dCompU (i : ℤ) : V.piece i →ₗ[R] V.piece i :=
  (V.pieceCast (add_sub_cancel_right i 1)).toLinearMap.comp ((V.D (i + 1)).comp (V.u i))

/-- Rearranged graded Weyl relation $D_{i+1}(u_i(x)) = u_{i-1}(D_i(x)) + x$ in `V.piece i`. -/
@[simp, grind =]
theorem D_u_eq (i : ℤ) (x : V.piece i) : V.dCompU i x = V.uCompD i x + x := by
  simpa only [dCompU, uCompD, uIn, LinearMap.comp_apply, LinearEquiv.coe_coe, pieceCast_eq_cast]
    using eq_add_of_sub_eq' (V.weyl_rel i x)

/-- Total direct-sum $R$-module $\bigoplus_{i \in \mathbb{Z}} V_i$. -/
abbrev totalModule : Type v := ⨁ i : ℤ, V.piece i

/-- Total degree-raising endomorphism $u$ on `V.totalModule`. -/
def totalU : Module.End R V.totalModule :=
  DirectSum.toModule R ℤ V.totalModule fun i ↦
    (DirectSum.lof R ℤ V.piece (i + 1)).comp (V.u i)

/-- Total degree-lowering endomorphism $D$ on `V.totalModule`. -/
def totalD : Module.End R V.totalModule :=
  DirectSum.toModule R ℤ V.totalModule fun i ↦
    (DirectSum.lof R ℤ V.piece (i - 1)).comp (V.D i)

@[simp, grind =]
theorem totalU_lof (i : ℤ) (x : V.piece i) :
    V.totalU (DirectSum.lof R ℤ V.piece i x) = DirectSum.lof R ℤ V.piece (i + 1) (V.u i x) :=
  DirectSum.toModule_lof R i x

@[simp, grind =]
theorem totalD_lof (i : ℤ) (x : V.piece i) :
    V.totalD (DirectSum.lof R ℤ V.piece i x) = DirectSum.lof R ℤ V.piece (i - 1) (V.D i x) :=
  DirectSum.toModule_lof R i x

private theorem lof_pieceCast {i j : ℤ} (h : i = j) (x : V.piece i) :
    DirectSum.lof R ℤ V.piece j (V.pieceCast h x) = DirectSum.lof R ℤ V.piece i x := by
  subst h; rfl

/-- The total operators `V.totalU` and `V.totalD` satisfy $D u - u D = 1$ on `V.totalModule`. -/
theorem totalD_mul_totalU_sub : V.totalD * V.totalU - V.totalU * V.totalD = 1 := by
  apply DirectSum.linearMap_ext R
  intro i
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    one_apply_eq_self, totalU_lof, totalD_lof]
  rw [← V.lof_pieceCast (add_sub_cancel_right i 1), ← V.lof_pieceCast (sub_add_cancel i 1)]
  change DirectSum.lof R ℤ V.piece i (V.dCompU i x) -
      DirectSum.lof R ℤ V.piece i (V.uCompD i x) = DirectSum.lof R ℤ V.piece i x
  rw [V.D_u_eq i x, map_add, add_sub_cancel_left]

/-- The total operators `(V.totalU, V.totalD)` form a single-variable `IsWeylPair`. -/
theorem isWeylPair_total : IsWeylPair (fun _ : Unit ↦ V.totalU) (fun _ : Unit ↦ V.totalD) :=
  (weyl_iff_isWeylPair_unit V.totalU V.totalD).mp V.totalD_mul_totalU_sub

/-- Canonical $R$-algebra representation
`WeylAlgebra R Unit →ₐ[R] Module.End R V.totalModule`. -/
def weylAlgebraHom : WeylAlgebra R Unit →ₐ[R] Module.End R V.totalModule :=
  weylAlgebraUnitHom V.totalU V.totalD V.totalD_mul_totalU_sub

@[simp, grind =]
theorem weylAlgebraHom_X : V.weylAlgebraHom (WeylAlgebra.X R ()) = V.totalU :=
  weylAlgebraUnitHom_X V.totalU V.totalD V.totalD_mul_totalU_sub

@[simp, grind =]
theorem weylAlgebraHom_D : V.weylAlgebraHom (WeylAlgebra.D R ()) = V.totalD :=
  weylAlgebraUnitHom_D V.totalU V.totalD V.totalD_mul_totalU_sub

private theorem u_pieceCast {i j : ℤ} (h : i = j) (x : V.piece i) :
    V.u j (V.pieceCast h x) = V.pieceCast (congrArg (· + 1) h) (V.u i x) := by subst h; rfl

private theorem D_pieceCast {i j : ℤ} (h : i = j) (x : V.piece i) :
    V.D j (V.pieceCast h x) = V.pieceCast (congrArg (· - 1) h) (V.D i x) := by subst h; rfl

/-- Degree-shift twist `V.twist k` ($V\{k\}$) with `(V.twist k).piece i = V.piece (i + k)`. -/
def twist (k : ℤ) : FilteredWeylModule.{u, v} R where
  piece i := V.piece (i + k)
  u i := (V.pieceCast (by omega : (i + k) + 1 = (i + 1) + k)).toLinearMap.comp (V.u (i + k))
  D i := (V.pieceCast (by omega : (i + k) - 1 = (i - 1) + k)).toLinearMap.comp (V.D (i + k))
  weyl_rel i x := by
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [V.D_pieceCast (by omega : (i + k) + 1 = (i + 1) + k),
      V.u_pieceCast (by omega : (i + k) - 1 = (i - 1) + k), pieceCast_trans, pieceCast_trans,
      ← V.pieceCast_eq_cast (congrArg (· + k) (add_sub_cancel_right i 1)),
      ← V.pieceCast_eq_cast (congrArg (· + k) (sub_add_cancel i 1)),
      pieceCast_trans, pieceCast_trans]
    change V.dCompU (i + k) x - V.uCompD (i + k) x = x
    rw [V.D_u_eq (i + k) x, add_sub_cancel_left]

@[simp, grind =]
theorem twist_piece (k i : ℤ) : (V.twist k).piece i = V.piece (i + k) := rfl

/-- The degree-$i$ Sen operator $\Theta_i = u_{i-1} \circ D_i - i \cdot \mathrm{id}$ on
`V.piece i`. -/
def senOp (i : ℤ) : V.piece i →ₗ[R] V.piece i :=
  V.uCompD i - (i : R) • LinearMap.id

/-- Definitional formula for `V.senOp i`. -/
theorem senOp_def (i : ℤ) : V.senOp i = V.uCompD i - (i : R) • LinearMap.id := rfl

@[simp, grind =]
theorem senOp_apply (i : ℤ) (x : V.piece i) : V.senOp i x = V.uCompD i x - (i : R) • x := rfl

/-- Associated `SenModule R` on the $i$-th graded piece `V.piece i`. -/
def toSenModule (i : ℤ) : SenModule.{u, v} R where
  carrier := V.piece i
  senOp := V.senOp i

/-- Alternative presentation $\Theta_i(x) = D_{i+1}(u_i(x)) - (i + 1) \cdot x$. -/
theorem senOp_eq_D_u_sub (i : ℤ) (x : V.piece i) :
    V.senOp i x = V.dCompU i x - ((i + 1 : ℤ) : R) • x := by
  rw [senOp_apply, V.D_u_eq i x, Int.cast_add, Int.cast_one, add_smul, one_smul]; abel

/-- In degree $-1$, the Sen operator simplifies to $\Theta_{-1} = D_0 \circ u_{-1}$. -/
@[grind =]
theorem senOp_neg_one_eq_D_u (x : V.piece (-1)) : V.senOp (-1) x = V.dCompU (-1) x := by
  rw [V.senOp_eq_D_u_sub (-1) x]; simp

/-- Factorization identity $\Theta_i(x) + i \cdot x = u_{i-1}(D_i(x))$. -/
theorem senOp_add_intCast_eq_u_D (i : ℤ) (x : V.piece i) :
    V.senOp i x + (i : R) • x = V.uCompD i x := by
  rw [senOp_apply, sub_add_cancel]

/-- Ladder commutativity for $u$: $u_i(\Theta_i(x)) = \Theta_{i+1}(u_i(x))$. -/
theorem u_comp_senOp (i : ℤ) (x : V.piece i) :
    V.u i (V.senOp i x) = V.senOp (i + 1) (V.u i x) := by
  rw [V.senOp_eq_D_u_sub i x, map_sub, map_smul, senOp_apply]
  congr 1
  change V.u i (V.pieceCast (add_sub_cancel_right i 1) (V.D (i + 1) (V.u i x))) =
    V.pieceCast (sub_add_cancel (i + 1) 1) (V.u ((i + 1) - 1) (V.D (i + 1) (V.u i x)))
  rw [V.u_pieceCast (add_sub_cancel_right i 1)]

/-- Ladder commutativity for $D$: $D_{i+1}(\Theta_{i+1}(x)) = \Theta_i(D_{i+1}(x))$. -/
theorem D_comp_senOp (i : ℤ) (x : V.piece (i + 1)) :
    V.D (i + 1) (V.senOp (i + 1) x) =
      V.pieceCast (add_sub_cancel_right i 1).symm
        (V.senOp i (V.pieceCast (add_sub_cancel_right i 1) (V.D (i + 1) x))) := by
  rw [senOp_apply, map_sub, map_smul,
    V.senOp_eq_D_u_sub i (V.pieceCast (add_sub_cancel_right i 1) (V.D (i + 1) x)),
    map_sub, map_smul, pieceCast_trans, pieceCast_rfl]
  congr 1
  change V.D (i + 1) (V.pieceCast (sub_add_cancel (i + 1) 1) (V.u ((i + 1) - 1) (V.D (i + 1) x))) =
    V.pieceCast (add_sub_cancel_right i 1).symm
      (V.pieceCast (add_sub_cancel_right i 1)
        (V.D (i + 1) (V.u i (V.pieceCast (add_sub_cancel_right i 1) (V.D (i + 1) x)))))
  rw [pieceCast_trans, pieceCast_rfl, V.u_pieceCast (add_sub_cancel_right i 1)]

@[simp, grind =]
theorem uCompD_eq_uIn_D (i : ℤ) (x : V.piece i) : V.uCompD i x = V.uIn i (V.D i x) := rfl

@[grind =]
theorem dCompU_neg_one_eq_D_uIn (x : V.piece (-1)) :
    V.dCompU (-1) x = V.D 0 (V.uIn 0 x) := by
  change V.pieceCast (add_sub_cancel_right (-1 : ℤ) 1) (V.D (-1 + 1) (V.u (-1) x)) =
    V.D 0 (V.pieceCast (sub_add_cancel (0 : ℤ) 1) (V.u (0 - 1) x))
  have h1 : (-1 : ℤ) + 1 = 0 := by omega
  rw [show V.pieceCast (sub_add_cancel (0 : ℤ) 1) (V.u (0 - 1) x) = V.pieceCast h1 (V.u (-1) x)
    from rfl, V.D_pieceCast h1]

/-- Associated graded piece $\mathrm{gr}_i(V) = V_i / \mathrm{im}(u_{i-1})$. -/
abbrev gradedPiece (i : ℤ) : Type v := V.piece i ⧸ LinearMap.range (V.uIn i)

private theorem senOp_pieceCast {a b : ℤ} (h : a = b) (y : V.piece a) :
    V.pieceCast h (V.senOp a y) = V.senOp b (V.pieceCast h y) := by subst h; rfl

private theorem uIn_comp_senOp (i : ℤ) (z : V.piece (i - 1)) :
    V.uIn i (V.senOp (i - 1) z) = V.senOp i (V.uIn i z) := by
  change V.pieceCast (sub_add_cancel i 1) (V.u (i - 1) (V.senOp (i - 1) z)) =
    V.senOp i (V.pieceCast (sub_add_cancel i 1) (V.u (i - 1) z))
  rw [V.u_comp_senOp (i - 1) z, V.senOp_pieceCast (sub_add_cancel i 1)]

private theorem D_comp_senOp_self (i : ℤ) (x : V.piece i) :
    V.D i (V.senOp i x) = V.senOp (i - 1) (V.D i x) := by
  have h : (i - 1) + 1 = i := sub_add_cancel i 1
  have h1 := V.D_comp_senOp (i - 1) (V.pieceCast h.symm x)
  rw [← V.senOp_pieceCast h.symm x, V.D_pieceCast h.symm, V.D_pieceCast h.symm] at h1
  simpa [pieceCast_trans] using congrArg (V.pieceCast (add_sub_cancel_right (i - 1) 1)) h1

/-- Sen operator induced on the associated graded piece $\mathrm{gr}_i(V)$. -/
def gradedSenOp (i : ℤ) : V.gradedPiece i →ₗ[R] V.gradedPiece i :=
  Submodule.mapQ (LinearMap.range (V.uIn i)) (LinearMap.range (V.uIn i)) (V.senOp i)
    (by rintro y ⟨z, rfl⟩; exact ⟨V.senOp (i - 1) z, V.uIn_comp_senOp i z⟩)

@[simp, grind =]
theorem gradedSenOp_mk (i : ℤ) (x : V.piece i) :
    V.gradedSenOp i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (V.senOp i x) :=
  rfl

/-- On the associated graded piece $\mathrm{gr}_i(V)$, the Sen operator acts as scalar
multiplication by $-i$. -/
theorem gradedSenOp_eq_neg_smul (i : ℤ) :
    V.gradedSenOp i = ((-i : ℤ) : R) • LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.smul_apply, LinearMap.id_apply, gradedSenOp_mk, senOp_apply, uCompD_eq_uIn_D,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have hdiff : V.uIn i (V.D i x) - (i : R) • x - ((-i : ℤ) : R) • x = V.uIn i (V.D i x) := by
    rw [Int.cast_neg, neg_smul]; abel
  rw [hdiff]
  exact ⟨V.D i x, rfl⟩

/-! ### 4. Inductive Sen Invertibility Theorem -/

private theorem bijective_senOp_step {j : ℤ}
    (hprev : Function.Bijective (V.senOp (j - 1))) (hunit : IsUnit ((-j : ℤ) : R)) :
    Function.Bijective (V.senOp j) := by
  obtain ⟨e, he⟩ := hunit
  have he_mul : ((e⁻¹ : Rˣ) : R) * ((-j : ℤ) : R) = 1 := by rw [← he]; exact Units.inv_mul e
  constructor
  · intro x₁ x₂ hxeq
    have hsub : V.senOp j (x₁ - x₂) = 0 := by rw [map_sub, hxeq, sub_self]
    have hD0 : V.senOp (j - 1) (V.D j (x₁ - x₂)) = 0 := by
      rw [← V.D_comp_senOp_self j, hsub, map_zero]
    have hDx : V.D j (x₁ - x₂) = 0 :=
      hprev.1 (hD0.trans (map_zero (V.senOp (j - 1))).symm)
    have hsmul : ((-j : ℤ) : R) • (x₁ - x₂) = 0 := by
      rw [senOp_apply, uCompD_eq_uIn_D, hDx, map_zero, zero_sub] at hsub
      simpa [Int.cast_neg, neg_smul] using hsub
    have hdiff : x₁ - x₂ = 0 := by
      calc x₁ - x₂ = (1 : R) • (x₁ - x₂) := (one_smul R _).symm
        _ = (((e⁻¹ : Rˣ) : R) * ((-j : ℤ) : R)) • (x₁ - x₂) := by rw [he_mul]
        _ = ((e⁻¹ : Rˣ) : R) • (((-j : ℤ) : R) • (x₁ - x₂)) := mul_smul _ _ _
        _ = 0 := by rw [hsmul, smul_zero]
    exact sub_eq_zero.mp hdiff
  · intro y
    obtain ⟨z, hz⟩ := hprev.2 (V.D j y)
    refine ⟨((e⁻¹ : Rˣ) : R) • (y - V.uIn j z), ?_⟩
    rw [map_smul, map_sub, ← V.uIn_comp_senOp j z, hz, senOp_apply, uCompD_eq_uIn_D]
    have hsimpl :
        V.uIn j (V.D j y) - (j : R) • y - V.uIn j (V.D j y) = ((-j : ℤ) : R) • y := by
      rw [Int.cast_neg, neg_smul]; abel
    rw [hsimpl, ← mul_smul, he_mul, one_smul]

/-- **Inductive Sen Invertibility Theorem**: if `V.piece j` is subsingleton for all $j < w$ and
$-j$ is a unit in $R$ for every $w \le j \le i$, then `V.senOp i` is bijective. -/
theorem bijective_senOp_of_lowerBound {w i : ℤ}
    (hvan : ∀ j < w, Subsingleton (V.piece j))
    (hunits : ∀ j, w ≤ j → j ≤ i → IsUnit ((-j : ℤ) : R)) :
    Function.Bijective (V.senOp i) := by
  by_cases hwi : i < w
  · have hsub : Subsingleton (V.piece i) := hvan i hwi
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · push Not at hwi
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hwi)
    obtain rfl : i = w + n := by omega
    suffices ∀ m : ℕ, m ≤ n → Function.Bijective (V.senOp (w + m)) from this n le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      have hsub : Subsingleton (V.piece (w + 0 - 1)) := hvan (w + 0 - 1) (by omega)
      exact V.bijective_senOp_step
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
        (hunits (w + 0) (by omega) (by omega))
    | succ m ih =>
      intro hm
      have hprev : Function.Bijective (V.senOp (w + ↑(m + 1) - 1)) := by
        rw [show w + ↑(m + 1) - 1 = w + ↑m by push_cast; omega]
        exact ih (Nat.le_of_succ_le hm)
      exact V.bijective_senOp_step hprev (hunits (w + ↑(m + 1)) (by omega) (by omega))

private theorem injective_senOp_add_intCast_step {i j : ℤ}
    (hprev : Function.Injective (V.senOp (j - 1) + (i : R) • LinearMap.id :
      Module.End R (V.piece (j - 1))))
    (htf : ∀ x : V.piece j, ((i - j : ℤ) : R) • x = 0 → x = 0) :
    Function.Injective (V.senOp j + (i : R) • LinearMap.id : Module.End R (V.piece j)) := by
  intro x₁ x₂ hxeq
  have hsub : V.senOp j (x₁ - x₂) + (i : R) • (x₁ - x₂) = 0 := by
    have h0 :
        (V.senOp j + (i : R) • LinearMap.id : Module.End R (V.piece j)) (x₁ - x₂) = 0 := by
      rw [map_sub, hxeq, sub_self]
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] using h0
  have hD0 :
      (V.senOp (j - 1) + (i : R) • LinearMap.id :
        Module.End R (V.piece (j - 1))) (V.D j (x₁ - x₂)) = 0 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, ← V.D_comp_senOp_self j,
      ← map_smul, ← map_add, hsub, map_zero]
  have hDx : V.D j (x₁ - x₂) = 0 :=
    hprev (hD0.trans (map_zero
      (V.senOp (j - 1) + (i : R) • LinearMap.id : Module.End R (V.piece (j - 1)))).symm)
  have hsmul : ((i - j : ℤ) : R) • (x₁ - x₂) = 0 := by
    rw [senOp_apply, uCompD_eq_uIn_D, hDx, map_zero, zero_sub] at hsub
    rw [Int.cast_sub, sub_smul, sub_eq_neg_add]
    exact hsub
  exact sub_eq_zero.mp (htf (x₁ - x₂) hsmul)

/-- **Inductive Shifted-Sen Injectivity**: if `V.piece j` is subsingleton for all $j < w$ and
multiplication by $i - j$ has trivial kernel on `V.piece j` for every $w \le j \le k$, then
$\Theta_k + i \cdot \mathrm{id}$ is injective on `V.piece k`. -/
theorem injective_senOp_add_intCast_of_lowerBound {w i k : ℤ}
    (hvan : ∀ j < w, Subsingleton (V.piece j))
    (htf : ∀ j, w ≤ j → j ≤ k →
      ∀ x : V.piece j, ((i - j : ℤ) : R) • x = 0 → x = 0) :
    Function.Injective (V.senOp k + (i : R) • LinearMap.id : V.piece k →ₗ[R] V.piece k) := by
  by_cases hwk : k < w
  · have hsub : Subsingleton (V.piece k) := hvan k hwk
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  · push Not at hwk
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hwk)
    obtain rfl : k = w + n := by omega
    suffices ∀ m : ℕ, m ≤ n →
        Function.Injective
          (V.senOp (w + m) + (i : R) • LinearMap.id : Module.End R (V.piece (w + m))) from
      this n le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      have hsub : Subsingleton (V.piece (w + (0 : ℕ) - 1)) := hvan (w + (0 : ℕ) - 1) (by omega)
      exact V.injective_senOp_add_intCast_step (fun _ _ _ ↦ Subsingleton.elim _ _)
        (htf (w + (0 : ℕ)) (by omega) (by omega))
    | succ m ih =>
      intro hm
      have hprev :
          Function.Injective
            (V.senOp (w + ↑(m + 1) - 1) + (i : R) • LinearMap.id :
              Module.End R (V.piece (w + ↑(m + 1) - 1))) := by
        rw [show w + ↑(m + 1) - 1 = w + ↑m by push_cast; omega]
        exact ih (Nat.le_of_succ_le hm)
      exact V.injective_senOp_add_intCast_step hprev
        (htf (w + ↑(m + 1)) (by omega) (by omega))

private theorem D_uIn_eq_senOp_add (i : ℤ) (y : V.piece (i - 1)) :
    V.D i (V.uIn i y) =
      (V.senOp (i - 1) + (i : R) • LinearMap.id : Module.End R (V.piece (i - 1))) y := by
  have hd : V.D i (V.uIn i y) = V.dCompU (i - 1) y := by
    change V.D i (V.pieceCast (sub_add_cancel i 1) (V.u (i - 1) y)) =
      V.pieceCast (add_sub_cancel_right (i - 1) 1) (V.D ((i - 1) + 1) (V.u (i - 1) y))
    exact V.D_pieceCast (sub_add_cancel i 1) (V.u (i - 1) y)
  rw [hd, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    V.senOp_eq_D_u_sub (i - 1) y, sub_add_cancel, sub_add_cancel]

/-- **Rigidity of $D$-commuting operators in $\mathrm{im}(u)$**: if `V.piece j` is subsingleton
for all $j < w$, multiplication by $m - j$ has trivial kernel on `V.piece j` for all
$w \le j < m \le i$, and a graded endomorphism family `f` commutes with $D$ and lands in
$\mathrm{im}(u_{j-1})$ for $w \le j \le i$, then `f i = 0`. -/
theorem eq_zero_of_comm_D_of_mem_range_uIn {w i : ℤ}
    (f : ∀ j : ℤ, V.piece j →ₗ[R] V.piece j)
    (hvan : ∀ j < w, Subsingleton (V.piece j))
    (htf : ∀ j, w ≤ j → j < i → ∀ m : ℤ, j < m → m ≤ i →
      ∀ x : V.piece j, ((m - j : ℤ) : R) • x = 0 → x = 0)
    (hcomm : ∀ j x, V.D j (f j x) = f (j - 1) (V.D j x))
    (hrange : ∀ j, w ≤ j → j ≤ i →
      ∀ x : V.piece j, f j x ∈ LinearMap.range (V.uIn j)) :
    f i = 0 := by
  by_cases hwi : i < w
  · have hsub : Subsingleton (V.piece i) := hvan i hwi
    ext x; exact Subsingleton.elim _ _
  · push Not at hwi
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hwi)
    obtain rfl : i = w + n := by omega
    suffices ∀ m : ℕ, m ≤ n → f (w + m) = 0 from this n le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      have hsub : Subsingleton (V.piece (w + (0 : ℕ) - 1)) := hvan (w + (0 : ℕ) - 1) (by omega)
      ext x
      obtain ⟨y, hy⟩ := hrange (w + (0 : ℕ)) (by omega) (by omega) x
      rw [LinearMap.zero_apply, ← hy, Subsingleton.elim y 0, map_zero]
    | succ m ih =>
      intro hm
      have hprev : f (w + ↑(m + 1) - 1) = 0 := by
        rw [show w + ↑(m + 1) - 1 = w + ↑m by push_cast; omega]
        exact ih (Nat.le_of_succ_le hm)
      have hinj :
          Function.Injective
            (V.senOp (w + ↑(m + 1) - 1) + ((w + ↑(m + 1) : ℤ) : R) • LinearMap.id :
              V.piece (w + ↑(m + 1) - 1) →ₗ[R] V.piece (w + ↑(m + 1) - 1)) :=
        V.injective_senOp_add_intCast_of_lowerBound hvan fun j hwj hjk ↦
          htf j hwj (by omega) (w + ↑(m + 1)) (by omega) (by omega)
      ext x
      obtain ⟨y, hy⟩ := hrange (w + ↑(m + 1)) (by omega) (by omega) x
      have hDy :
          (V.senOp (w + ↑(m + 1) - 1) + ((w + ↑(m + 1) : ℤ) : R) • LinearMap.id :
            V.piece (w + ↑(m + 1) - 1) →ₗ[R] V.piece (w + ↑(m + 1) - 1)) y = 0 := by
        rw [← V.D_uIn_eq_senOp_add, hy, hcomm, hprev, LinearMap.zero_apply]
      have hy0 : y = 0 := hinj (hDy.trans (map_zero _).symm)
      rw [LinearMap.zero_apply, ← hy, hy0, map_zero]

/-- **Sen Operator Uniqueness Theorem**: on a lower-bounded `FilteredWeylModule` satisfying the
positive-difference torsion-freeness hypothesis below degree $i$, any graded $R$-linear family
`θ` commuting with $D$ and acting as $-j$ on $\mathrm{gr}_j(V) = V_j / \mathrm{im}(u_{j-1})$ for
$w \le j \le i$ agrees with `V.senOp i` in degree $i$. -/
theorem eq_senOp_of_comm_D_of_graded_eq {w i : ℤ}
    (θ : ∀ j : ℤ, V.piece j →ₗ[R] V.piece j)
    (hvan : ∀ j < w, Subsingleton (V.piece j))
    (htf : ∀ j, w ≤ j → j < i → ∀ m : ℤ, j < m → m ≤ i →
      ∀ x : V.piece j, ((m - j : ℤ) : R) • x = 0 → x = 0)
    (hcomm : ∀ j x, V.D j (θ j x) = θ (j - 1) (V.D j x))
    (hgr : ∀ j, w ≤ j → j ≤ i →
      ∀ x : V.piece j, θ j x + (j : R) • x ∈ LinearMap.range (V.uIn j)) :
    θ i = V.senOp i := by
  have hdiff : θ i - V.senOp i = 0 := by
    refine V.eq_zero_of_comm_D_of_mem_range_uIn (fun j ↦ θ j - V.senOp j) hvan htf ?_ ?_
    · intro j x
      rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hcomm, V.D_comp_senOp_self]
    · intro j hwj hji x
      have h1 : θ j x + (j : R) • x ∈ LinearMap.range (V.uIn j) := hgr j hwj hji x
      have h2 : V.senOp j x + (j : R) • x ∈ LinearMap.range (V.uIn j) :=
        ⟨V.D j x, (V.senOp_add_intCast_eq_u_D j x).symm⟩
      have hsub := (LinearMap.range (V.uIn j)).sub_mem h1 h2
      simpa only [LinearMap.sub_apply, add_sub_add_right_eq_sub] using hsub
  exact sub_eq_zero.mp hdiff

/-! ### 5. $3 \times 3$ Fibre Comparison -/

/-- Canonical $R$-linear map $\ker(D_0) \to V_0 / \mathrm{im}(u_{-1}) = \mathrm{gr}_0(V)$
sending $\langle x, \_ \rangle \mapsto \overline{x}$. -/
def kerDToGraded : LinearMap.ker (V.D 0) →ₗ[R] V.gradedPiece 0 :=
  (Submodule.mkQ (LinearMap.range (V.uIn 0))).comp (LinearMap.ker (V.D 0)).subtype

@[simp, grind =]
theorem kerDToGraded_apply (x : LinearMap.ker (V.D 0)) :
    V.kerDToGraded x = Submodule.Quotient.mk x.1 := rfl

/-- **$3 \times 3$ Fibre Comparison**: if $\Theta_{-1} = D_0 \circ u_{-1}$ is bijective, then
the canonical map `V.kerDToGraded : ker(D_0) → gr_0(V)` is bijective. -/
theorem bijective_kerDToGraded_of_bijective_senOp_neg_one
    (hbij : Function.Bijective (V.senOp (-1))) :
    Function.Bijective V.kerDToGraded := by
  constructor
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    change Submodule.Quotient.mk x₁ = Submodule.Quotient.mk x₂ at heq
    rw [Submodule.Quotient.eq] at heq
    obtain ⟨z, hz⟩ := heq
    have hD0 : V.senOp (-1) z = 0 := by
      rw [V.senOp_neg_one_eq_D_u, V.dCompU_neg_one_eq_D_uIn, hz, map_sub,
        LinearMap.mem_ker.mp hx₁, LinearMap.mem_ker.mp hx₂, sub_self]
    have hz0 : z = 0 := hbij.1 (hD0.trans (map_zero (V.senOp (-1))).symm)
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz⟩ := hbij.2 (V.D 0 y)
    have hker : y - V.uIn 0 z ∈ LinearMap.ker (V.D 0) := by
      rw [LinearMap.mem_ker, map_sub, ← V.dCompU_neg_one_eq_D_uIn, ← V.senOp_neg_one_eq_D_u, hz,
        sub_self]
    refine ⟨⟨y - V.uIn 0 z, hker⟩, ?_⟩
    change Submodule.Quotient.mk (y - V.uIn 0 z) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    exact ⟨-z, by rw [map_neg]; abel⟩

/-- Exact kernel equivalence $\ker(\Theta_{-1}) \simeq_R \ker(\mathrm{kerDToGraded})$ whenever
$u_{-1}$ is injective. -/
noncomputable def kerSenNegOneEquiv (hu : Function.Injective (V.uIn 0)) :
    LinearMap.ker (V.senOp (-1)) ≃ₗ[R] LinearMap.ker V.kerDToGraded := by
  let f : LinearMap.ker (V.senOp (-1)) →ₗ[R] LinearMap.ker V.kerDToGraded :=
    { toFun := fun z ↦
        ⟨⟨V.uIn 0 z.1, by
            rw [LinearMap.mem_ker, ← V.dCompU_neg_one_eq_D_uIn, ← V.senOp_neg_one_eq_D_u]
            exact LinearMap.mem_ker.mp z.2⟩,
          by
            rw [LinearMap.mem_ker, kerDToGraded_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨z.1, rfl⟩⟩
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun r a ↦ by ext; simp }
  refine LinearEquiv.ofBijective f ⟨fun a b hab ↦ ?_, ?_⟩
  · exact Subtype.ext (hu (congrArg (fun t ↦ t.1.1) hab))
  · rintro ⟨⟨x, hx⟩, hqx⟩
    rw [LinearMap.mem_ker, kerDToGraded_apply, Submodule.Quotient.mk_eq_zero] at hqx
    obtain ⟨z, hz⟩ := hqx
    let z' : V.piece (-1) := z
    have hz_ker : z' ∈ LinearMap.ker (V.senOp (-1)) := by
      rw [LinearMap.mem_ker, V.senOp_neg_one_eq_D_u, V.dCompU_neg_one_eq_D_uIn, hz]
      exact LinearMap.mem_ker.mp hx
    exact ⟨⟨z', hz_ker⟩, by ext; exact hz⟩

@[simp, grind =]
theorem kerSenNegOneEquiv_apply (hu : Function.Injective (V.uIn 0))
    (z : LinearMap.ker (V.senOp (-1))) :
    ((V.kerSenNegOneEquiv hu z).1 : V.piece 0) = V.uIn 0 (z.1 : V.piece (0 - 1)) :=
  rfl

/-- Exact cokernel equivalence
$V_{-1} / \mathrm{im}(\Theta_{-1}) \simeq_R \mathrm{gr}_0(V) / \mathrm{im}(\mathrm{kerDToGraded})$
whenever $D_0$ is surjective. -/
noncomputable def cokerSenNegOneEquiv (hD : Function.Surjective (V.D 0)) :
    (V.piece (-1) ⧸ LinearMap.range (V.senOp (-1))) ≃ₗ[R]
      (V.gradedPiece 0 ⧸ LinearMap.range V.kerDToGraded) := by
  let ψ : V.gradedPiece 0 →ₗ[R] (V.piece (-1) ⧸ LinearMap.range (V.senOp (-1))) :=
    Submodule.liftQ (LinearMap.range (V.uIn 0))
      ((Submodule.mkQ (LinearMap.range (V.senOp (-1)))).comp (V.D 0))
      (by
        rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, ← V.dCompU_neg_one_eq_D_uIn, ← V.senOp_neg_one_eq_D_u]
        exact ⟨z, rfl⟩)
  let φ : (V.gradedPiece 0 ⧸ LinearMap.range V.kerDToGraded) →ₗ[R]
      (V.piece (-1) ⧸ LinearMap.range (V.senOp (-1))) :=
    Submodule.liftQ (LinearMap.range V.kerDToGraded) ψ
      (by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (V.D 0 x) = 0
        rw [LinearMap.mem_ker.mp hx, Submodule.Quotient.mk_zero])
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ r₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ r₂
      change Submodule.Quotient.mk (V.D 0 x₁) = Submodule.Quotient.mk (V.D 0 x₂) at hq
      rw [Submodule.Quotient.eq] at hq ⊢
      obtain ⟨z, hz⟩ := hq
      have hker : x₁ - x₂ - V.uIn 0 z ∈ LinearMap.ker (V.D 0) := by
        rw [LinearMap.mem_ker, map_sub, map_sub, ← V.dCompU_neg_one_eq_D_uIn,
          ← V.senOp_neg_one_eq_D_u, hz, sub_self]
      refine ⟨⟨x₁ - x₂ - V.uIn 0 z, hker⟩, ?_⟩
      change Submodule.Quotient.mk (x₁ - x₂ - V.uIn 0 z) =
        Submodule.Quotient.mk x₁ - Submodule.Quotient.mk x₂
      rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
      exact ⟨-z, by rw [map_neg]; abel⟩
    · intro w
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨x, hx⟩ := hD v
      exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk x),
        by change Submodule.Quotient.mk (V.D 0 x) = Submodule.Quotient.mk v; rw [hx]⟩
  exact (LinearEquiv.ofBijective φ hφ_bij).symm

@[simp, grind =]
theorem cokerSenNegOneEquiv_symm_mk (hD : Function.Surjective (V.D 0)) (x : V.piece 0) :
    (V.cokerSenNegOneEquiv hD).symm (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (V.D 0 x) :=
  rfl

end CoreAPI

/-! ### 6. Concrete `[Nontrivial]` Polynomial Witnesses and Sharpness -/

section PolynomialWitness

/-- Piece type for the canonical polynomial graded Weyl module: `R` for $i \ge 0$ (`Int.ofNat n`)
and `PUnit` for $i < 0$ (`Int.negSucc n`). -/
abbrev polyPiece (R : Type u) : ℤ → Type u
  | Int.ofNat _ => R
  | Int.negSucc _ => PUnit.{u + 1}

section PolyInstances

variable (R : Type u) [CommRing R]

/-- Additive group structure on `polyPiece R i`. -/
instance instAddCommGroupPolyPiece : ∀ i : ℤ, AddCommGroup (polyPiece R i)
  | Int.ofNat _ => inferInstanceAs (AddCommGroup R)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

/-- $R$-module structure on `polyPiece R i`. -/
instance instModulePolyPiece : ∀ i : ℤ, Module R (polyPiece R i)
  | Int.ofNat _ => inferInstanceAs (Module R R)
  | Int.negSucc _ => inferInstanceAs (Module R PUnit.{u + 1})

omit [CommRing R] in
/-- For $i < 0$, `polyPiece R i` is subsingleton. -/
theorem subsingleton_polyPiece_of_lt {i : ℤ} (hi : i < 0) :
    Subsingleton (polyPiece R i) := by
  cases i with
  | ofNat n => exact absurd hi (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc n => exact inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Transport equivalence `polyPiece R i ≃ₗ[R] polyPiece R j` along an equality `i = j`. -/
def polyPieceCast {i j : ℤ} (h : i = j) : polyPiece R i ≃ₗ[R] polyPiece R j :=
  match j, h with
  | _, rfl => LinearEquiv.refl R (polyPiece R i)

private theorem polyPieceCast_eq_cast {i j : ℤ} (h : i = j) (x : polyPiece R i) :
    polyPieceCast R h x = cast (congrArg (polyPiece R) h) x := by
  subst h; rfl

private theorem polyPieceCast_trans {i j k : ℤ} (h₁ : i = j) (h₂ : j = k)
    (x : polyPiece R i) :
    polyPieceCast R h₂ (polyPieceCast R h₁ x) = polyPieceCast R (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Degree-raising operator on `polyPiece R`: identity in degrees $\ge 0$ and zero in degrees
$< 0$. -/
def polyU : ∀ i : ℤ, polyPiece R i →ₗ[R] polyPiece R (i + 1)
  | Int.ofNat _ => LinearMap.id
  | Int.negSucc _ => 0

/-- Degree-lowering operator on `polyPiece R`: multiplication by $n + 1$ in degree $n + 1$ and zero
elsewhere. -/
def polyD : ∀ i : ℤ, polyPiece R i →ₗ[R] polyPiece R (i - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) =>
    (polyPieceCast R (add_sub_cancel_right (Int.ofNat n) 1).symm).toLinearMap.comp
      (((n + 1 : ℕ) : R) • (LinearMap.id : R →ₗ[R] R))
  | Int.negSucc _ => 0

private theorem polyU_polyPieceCast_ofNat (n : ℕ) {j : ℤ} (h : j = Int.ofNat n) (x : R) :
    polyPieceCast R (show j + 1 = Int.ofNat (n + 1) from h ▸ rfl)
      (polyU R j (polyPieceCast R h.symm x)) = x := by
  subst h; rfl

/-- Canonical polynomial graded Weyl module over any commutative ring `R`, with `piece i = R` for
$i \ge 0$ (representing $R \cdot X^i$) and `PUnit` for $i < 0$, $u_i = \mathrm{id}_R$ for $i \ge 0$,
and $D_i(r) = i \cdot r$ for $i > 0$. -/
def polyModule : FilteredWeylModule.{u, u} R where
  piece := polyPiece R
  u := polyU R
  D := polyD R
  weyl_rel i x := by
    cases i with
    | ofNat n =>
      have hDu :
          cast (congrArg (polyPiece R) (add_sub_cancel_right (Int.ofNat n) 1))
            (polyD R (Int.ofNat n + 1) (polyU R (Int.ofNat n) x)) =
          ((n + 1 : ℕ) : R) * (x : R) := by
        rw [← polyPieceCast_eq_cast R (add_sub_cancel_right (Int.ofNat n) 1)]
        change polyPieceCast R (add_sub_cancel_right (Int.ofNat n) 1)
          (polyPieceCast R (add_sub_cancel_right (Int.ofNat n) 1).symm
            (((n + 1 : ℕ) : R) • (x : R))) = ((n + 1 : ℕ) : R) * (x : R)
        rw [polyPieceCast_trans]
        exact smul_eq_mul _ _
      cases n with
      | zero =>
        have huD :
            cast (congrArg (polyPiece R) (sub_add_cancel (Int.ofNat 0) 1))
              (polyU R (Int.ofNat 0 - 1) (polyD R (Int.ofNat 0) x)) = (0 : R) := by
          rw [← polyPieceCast_eq_cast R (sub_add_cancel (Int.ofNat 0) 1)]
          have h0 : polyD R (Int.ofNat 0) x = 0 := rfl
          rw [h0, map_zero, map_zero]
        rw [hDu, huD]
        simp
      | succ n =>
        have huD :
            cast (congrArg (polyPiece R) (sub_add_cancel (Int.ofNat (n + 1)) 1))
              (polyU R (Int.ofNat (n + 1) - 1) (polyD R (Int.ofNat (n + 1)) x)) =
            ((n + 1 : ℕ) : R) * (x : R) := by
          rw [← polyPieceCast_eq_cast R (sub_add_cancel (Int.ofNat (n + 1)) 1)]
          have h1 : Int.ofNat (n + 1) - 1 = Int.ofNat n :=
            add_sub_cancel_right (Int.ofNat n) 1
          change polyPieceCast R
              (show Int.ofNat (n + 1) - 1 + 1 = Int.ofNat (n + 1) from h1 ▸ rfl)
            (polyU R (Int.ofNat (n + 1) - 1)
              (polyPieceCast R h1.symm (((n + 1 : ℕ) : R) • (x : R)))) =
            ((n + 1 : ℕ) : R) * (x : R)
          rw [polyU_polyPieceCast_ofNat R n h1]
          exact smul_eq_mul _ _
        rw [hDu, huD]
        push_cast
        ring
    | negSucc n =>
      exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- For $j < 0$, the degree-$j$ piece of `polyModule R` is subsingleton. -/
theorem subsingleton_polyModule_piece {j : ℤ} (hj : j < 0) :
    Subsingleton ((polyModule R).piece j) :=
  subsingleton_polyPiece_of_lt (R := R) hj

/-- For $j < k$, the degree-$j$ piece of `(polyModule R).twist (-k)` is subsingleton. -/
theorem subsingleton_polyModule_twist_neg {k j : ℤ} (hj : j < k) :
    Subsingleton (((polyModule R).twist (-k)).piece j) :=
  subsingleton_polyModule_piece R (by omega)

end PolyInstances

/-- **Positive witness over $\mathbb{Q}$**: for every $k \in \mathbb{N}$, the shifted polynomial
Weyl module `(polyModule ℚ).twist k` has lower bound $-k$ and bijective $\Theta_{-1}$ and
`kerDToGraded`. -/
theorem bijective_senOp_neg_one_polyModule_rat (k : ℕ) :
    Function.Bijective (((polyModule ℚ).twist (k : ℤ)).senOp (-1)) ∧
      Function.Bijective (((polyModule ℚ).twist (k : ℤ)).kerDToGraded) := by
  have hbij : Function.Bijective (((polyModule ℚ).twist (k : ℤ)).senOp (-1)) := by
    refine ((polyModule ℚ).twist (k : ℤ)).bijective_senOp_of_lowerBound (w := -(k : ℤ)) ?_ ?_
    · intro j hj; exact subsingleton_polyModule_piece ℚ (by omega)
    · intro j _ hji
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (by omega : -j ≠ 0))
  exact ⟨hbij,
    ((polyModule ℚ).twist (k : ℤ)).bijective_kerDToGraded_of_bijective_senOp_neg_one hbij⟩

/-- **Positive witness over $\mathbb{Z}/p\mathbb{Z}$**: for a prime $p$ and shift $k < p$,
`(polyModule (ZMod p)).twist k` has bijective $\Theta_{-1}$ and `kerDToGraded`. -/
theorem bijective_senOp_neg_one_polyModule_zmod (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : k < p) :
    Function.Bijective (((polyModule (ZMod p)).twist (k : ℤ)).senOp (-1)) ∧
      Function.Bijective (((polyModule (ZMod p)).twist (k : ℤ)).kerDToGraded) := by
  have hbij : Function.Bijective (((polyModule (ZMod p)).twist (k : ℤ)).senOp (-1)) := by
    refine ((polyModule (ZMod p)).twist (k : ℤ)).bijective_senOp_of_lowerBound (w := -(k : ℤ))
      ?_ ?_
    · intro j hj; exact subsingleton_polyModule_piece (ZMod p) (by omega)
    · intro j hkj hji
      have hndvd : ¬ (p : ℤ) ∣ (-j) := by
        rintro ⟨c, hc⟩
        have hpos_p : (0 : ℤ) < p := Nat.cast_pos.mpr hp.out.pos
        have hc_ge : 1 ≤ c := by nlinarith
        have h1 : (p : ℤ) ≤ -j := by nlinarith
        omega
      exact isUnit_iff_ne_zero.mpr fun h0 ↦
        hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (-j) p).mp h0)
  exact ⟨hbij,
    ((polyModule (ZMod p)).twist (k : ℤ)).bijective_kerDToGraded_of_bijective_senOp_neg_one
      hbij⟩

/-- **Negative sharpness witness over $\mathbb{Z}/p\mathbb{Z}$**: at shift $k = p$ (lower bound
$-p$), the Sen operator $\Theta_{-1}$ on `(polyModule (ZMod p)).twist p` vanishes on a nonzero
element, hence is not bijective (sharpness of the lower bound $-(p-1)$). -/
theorem not_bijective_senOp_neg_one_polyModule_zmod_p (p : ℕ) [hp : Fact p.Prime] :
    ¬ Function.Bijective (((polyModule (ZMod p)).twist (p : ℤ)).senOp (-1)) := by
  intro hbij
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  have hm : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = Int.ofNat m := by
    change (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = (m : ℤ); omega
  let e1 : (polyModule (ZMod (m + 1))).piece (Int.ofNat m) := (1 : ZMod (m + 1))
  let x : ((polyModule (ZMod (m + 1))).twist ((m + 1 : ℕ) : ℤ)).piece (-1) :=
    (polyModule (ZMod (m + 1))).pieceCast hm.symm e1
  have hx_ne : x ≠ 0 := by
    intro hx0
    let x' : (polyModule (ZMod (m + 1))).piece (-1 + ((m + 1 : ℕ) : ℤ)) := x
    have hx0' : x' = 0 := hx0
    have h1 : (polyModule (ZMod (m + 1))).pieceCast hm x' = 0 := by rw [hx0', map_zero]
    have hlhs : (polyModule (ZMod (m + 1))).pieceCast hm x' = e1 := by
      dsimp only [x', x]
      rw [pieceCast_trans, pieceCast_rfl]
    rw [hlhs] at h1
    have h1' : (1 : ZMod (m + 1)) = 0 := h1
    exact one_ne_zero h1'
  have hsen_zero :
      ((polyModule (ZMod (m + 1))).twist ((m + 1 : ℕ) : ℤ)).senOp (-1) x = 0 := by
    rw [FilteredWeylModule.senOp_neg_one_eq_D_u, FilteredWeylModule.dCompU_neg_one_eq_D_uIn]
    have hD_zero : ∀ y : (polyModule (ZMod (m + 1))).piece (Int.ofNat (m + 1)),
        (polyModule (ZMod (m + 1))).D (Int.ofNat (m + 1)) y = 0 := by
      have haux : ∀ r : ZMod (m + 1),
          polyPieceCast (ZMod (m + 1)) (add_sub_cancel_right (Int.ofNat m) 1).symm
            (((m + 1 : ℕ) : ZMod (m + 1)) • r) = 0 := fun r ↦ by
        rw [ZMod.natCast_self (m + 1), zero_smul, map_zero]
      exact fun y ↦ haux y
    have h0p : (0 : ℤ) + ((m + 1 : ℕ) : ℤ) = Int.ofNat (m + 1) := zero_add _
    let y0 : (polyModule (ZMod (m + 1))).piece (0 + ((m + 1 : ℕ) : ℤ)) :=
      ((polyModule (ZMod (m + 1))).twist ((m + 1 : ℕ) : ℤ)).uIn 0 x
    have hD0 : (polyModule (ZMod (m + 1))).D (0 + ((m + 1 : ℕ) : ℤ)) y0 = 0 := by
      have hcast := (polyModule (ZMod (m + 1))).D_pieceCast h0p y0
      rw [hD_zero] at hcast
      exact ((polyModule (ZMod (m + 1))).pieceCast (congrArg (· - 1) h0p)).injective
        (hcast.symm.trans (map_zero _).symm)
    change (polyModule (ZMod (m + 1))).pieceCast
        (by omega : (0 + ((m + 1 : ℕ) : ℤ)) - 1 = (-1 : ℤ) + ((m + 1 : ℕ) : ℤ))
        ((polyModule (ZMod (m + 1))).D (0 + ((m + 1 : ℕ) : ℤ)) y0) = 0
    rw [hD0, map_zero]
  exact hx_ne (hbij.1 (hsen_zero.trans (map_zero _).symm))

end PolynomialWitness

end FilteredWeylModule

end AlgebraicGeometry
