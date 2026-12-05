module

public import PaperLib.Dynamics.Algebraic.Expansive
public import PaperLib.Dynamics.Algebraic.LaurentL2Annihilation
public import PaperLib.Dynamics.Algebraic.LaurentPolynomial
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Periodic-Point Density for Abelian Algebraic $\mathbb{Z}^d$-Actions

This module proves the abelian core of the Kitchens--Schmidt periodic-point density theorem
(Kitchens--Schmidt 1989, Corollary 7.4; Schmidt 1995, Theorem 5.7) unconditionally under
standard Lean axioms:

1. **Finite quotients of $R_d$**: for every maximal ideal $\mathfrak{m} \triangleleft R_d =
   \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$ and every $k \in \mathbb{N}$, the quotient ring
   $R_d / \mathfrak{m}^k$ is finite (via Zariski's lemma over the Jacobson ring $\mathbb{Z}$).
2. **Krull intersection periodic density**: every compact Hausdorff abelian group $X$ with a
   continuous $\mathbb{Z}^d$-action by automorphisms whose Pontryagin dual $\widehat{X}$ is
   finitely generated over $R_d$ has dense $\mathbb{Z}^d$-periodic points.
3. **Expansive finite generation**: uniform expansivity on a compact Hausdorff abelian group $X$
   forces $\widehat{X}$ to be finitely generated over $R_d$.

## Main definitions

- `PaperLib.Dynamics.Topological.DualChar`: additive wrapper around `PontryaginDual X` carrying
  the `LaurentPolynomialZ d`-module structure induced by `PontryaginDual.laurentDualMul`.
- `PaperLib.Dynamics.Topological.powSubgroup`: the finite-index subgroup $(N \mathbb{Z})^d \le
  \mathbb{Z}^d$.
- `PaperLib.Dynamics.Topological.powIdeal`: the ideal $(u_1^N - 1, \dots, u_d^N - 1) \triangleleft
  R_d$.

## Main results

- `PaperLib.Dynamics.Topological.finite_quotient_pow_maximal_laurentPolynomialZ`
- `PaperLib.Dynamics.Topological.dense_periodicPts_zd_of_fg_dual`
- `PaperLib.Dynamics.Topological.fg_dual_of_isUniformlyExpansive`

## References

- B. Kitchens and K. Schmidt, *Automorphisms of compact groups*, Ergodic Theory Dynam. Systems
  **9** (1989), no. 4, 691--735, Corollary 7.4, DOI: `10.1017/s0143385700005290`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 5.7, DOI: `10.1007/978-3-0348-0277-2`.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators Pointwise Uniformity

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Finite Quotients of `LaurentPolynomialZ d` by Powers of Maximal Ideals -/

section FiniteQuotients

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ h ↦ Or.inl h, ?_⟩
    refine le_antisymm (le_sInf fun _ _ ↦ bot_le) fun n hn ↦ ?_
    change n = 0
    by_contra hn0
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
    have hmem : n ∈ Ideal.span {(p : ℤ)} := (Submodule.mem_sInf.mp hn) _ hmax
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hmem
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd
    omega
  · obtain ⟨a, rfl⟩ := Submodule.IsPrincipal.principal P
    have ha0 : a ≠ 0 := fun h ↦ hbot (by simp [h])
    have hprime : Prime a := by
      rw [← Ideal.span_singleton_prime ha0]; exact hP
    have hmax : (Ideal.span {a}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
    refine ⟨{Ideal.span {a}}, fun J hJ ↦ Or.inl (by rw [Set.mem_singleton_iff.mp hJ]; exact hmax),
      ?_⟩
    simp

private lemma finite_of_field_module_finite_int (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  classical
  have hchar : ringChar K ≠ 0 := by
    intro h0
    have hcp : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    have hint : IsIntegral ℤ ((2 : K)⁻¹) := Algebra.IsIntegral.isIntegral _
    obtain ⟨p, hp_monic, hp_eval⟩ := hint
    let n : ℕ := p.natDegree
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hpow : (2 : K) ^ n * Polynomial.aeval ((2 : K)⁻¹) p = 0 := by
      rw [Polynomial.aeval_def, hp_eval, mul_zero]
    rw [Polynomial.aeval_eq_sum_range] at hpow
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (((p.coeff i : ℤ) * (2 : ℤ) ^ (n - i) : ℤ) : K) = 0 := by
      rw [Finset.mul_sum] at hpow
      convert hpow using 2 with i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      push_cast
      rw [show (2 : K) ^ n = (2 : K) ^ (n - i) * (2 : K) ^ i by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      rw [inv_pow, zsmul_eq_mul]
      have h2i : (2 : K) ^ i ≠ 0 := pow_ne_zero i h2ne
      field_simp [h2i]
    rw [← Int.cast_sum] at hsum
    have hz : ∑ i ∈ Finset.range (n + 1), p.coeff i * (2 : ℤ) ^ (n - i) = 0 :=
      Int.cast_injective (α := K) (hsum.trans Int.cast_zero.symm)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      hp_monic.coeff_natDegree] at hz
    have hdvd : (2 : ℤ) ∣ ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hlt : i < n := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) _
    have h1 : (2 : ℤ) ∣ 1 := by
      have : (1 : ℤ) = -(∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - i)) := by linarith
      rw [this]; exact hdvd.neg_right
    omega
  let p : ℕ := ringChar K
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hchar
  have hp_zero : ∀ x : K, (p : ℤ) • x = 0 := fun x ↦ by
    rw [zsmul_eq_mul, Int.cast_natCast, ringChar.Nat.cast_ringChar, zero_mul]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := K)
  let φ : (s → Fin p) → K := fun c ↦ ∑ a : s, ((c a : ℕ) : ℤ) • (a : K)
  have hsurj : Function.Surjective φ := fun x ↦ by
    have hx : x ∈ Submodule.span ℤ (s : Set K) := by rw [hs]; trivial
    rw [Submodule.mem_span_set] at hx
    obtain ⟨f, hf_supp, rfl⟩ := hx
    let c : s → Fin p := fun a ↦
      ⟨(f a.1 % (p : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (f a.1) (Int.natCast_pos.mpr hp_pos)
        have hnn := Int.emod_nonneg (f a.1) (Int.natCast_ne_zero.mpr hchar)
        omega⟩
    refine ⟨c, ?_⟩
    change ∑ a : s, (((f a.1 % (p : ℤ)).toNat : ℕ) : ℤ) • (a : K) = f.sum fun a r ↦ r • a
    rw [Finsupp.sum, Finset.sum_subset (fun a ha ↦ Finset.mem_coe.mp (hf_supp ha))
      (fun a _ ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, zero_smul])]
    rw [← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnn : 0 ≤ f a.1 % (p : ℤ) := Int.emod_nonneg (f a.1) (Int.natCast_ne_zero.mpr hchar)
    have hmod : (((f a.1 % (p : ℤ)).toNat : ℕ) : ℤ) = f a.1 % (p : ℤ) := Int.toNat_of_nonneg hnn
    rw [hmod]
    have hdiv : f a.1 = (p : ℤ) * (f a.1 / (p : ℤ)) + f a.1 % (p : ℤ) :=
      (Int.mul_ediv_add_emod (f a.1) (p : ℤ)).symm
    have hdiff : f a.1 - f a.1 % (p : ℤ) = (f a.1 / (p : ℤ)) * (p : ℤ) := by linarith
    have hsub0 : (f a.1 - f a.1 % (p : ℤ)) • (a : K) = 0 := by
      rw [hdiff, mul_smul, hp_zero, smul_zero]
    rw [sub_smul, sub_eq_zero] at hsub0
    exact hsub0.symm
  exact Finite.of_surjective φ hsurj

private lemma finite_of_addMonoidHom_finite_ker_range {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hker : Finite f.ker) (hrng : Finite f.range) : Finite G := by
  classical
  let sec : f.range → G := fun y ↦ y.2.choose
  have hsec : ∀ y : f.range, f (sec y) = y.1 := fun y ↦ y.2.choose_spec
  let φ : f.ker × f.range → G := fun p ↦ p.1.1 + sec p.2
  have hsurj : Function.Surjective φ := fun g ↦ by
    let y : f.range := ⟨f g, ⟨g, rfl⟩⟩
    refine ⟨⟨⟨g - sec y, ?_⟩, y⟩, sub_add_cancel g (sec y)⟩
    rw [AddMonoidHom.mem_ker, map_sub, hsec, sub_self]
  exact Finite.of_surjective φ hsurj

/-- For every $d \in \mathbb{N}$, every maximal ideal $\mathfrak{m} \triangleleft R_d =
\mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, and every $k \in \mathbb{N}$, the quotient ring
$R_d / \mathfrak{m}^k$ is finite. -/
theorem finite_quotient_pow_maximal_laurentPolynomialZ (d : ℕ)
    (m : Ideal (LaurentPolynomialZ d)) [hm : m.IsMaximal] (k : ℕ) :
    Finite (LaurentPolynomialZ d ⧸ m ^ k) := by
  classical
  have hjac : IsJacobsonRing ℤ := isJacobsonRing_int
  have hnoeth : IsNoetherianRing (LaurentPolynomialZ d) := LaurentPolynomialZ.isNoetherianRing d
  have hfg_add : AddMonoid.FG (Fin d → ℤ) := by
    rw [← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]; infer_instance
  have hft_R : Algebra.FiniteType ℤ (LaurentPolynomialZ d) := inferInstance
  have hfin_m : Finite (LaurentPolynomialZ d ⧸ m) := by
    let _ : Field (LaurentPolynomialZ d ⧸ m) := Ideal.Quotient.field m
    have hft_Q : Algebra.FiniteType ℤ (LaurentPolynomialZ d ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
    have hmf : Module.Finite ℤ (LaurentPolynomialZ d ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing ℤ (LaurentPolynomialZ d ⧸ m)
    exact finite_of_field_module_finite_int (LaurentPolynomialZ d ⧸ m)
  induction k with
  | zero =>
    rw [pow_zero]
    have : Subsingleton (LaurentPolynomialZ d ⧸ (1 : Ideal (LaurentPolynomialZ d))) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq]
        exact (Ideal.one_eq_top (R := LaurentPolynomialZ d)).symm ▸ Submodule.mem_top⟩
    exact Finite.of_subsingleton
  | succ k ih =>
    have hle : m ^ (k + 1) ≤ m ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let q : (LaurentPolynomialZ d ⧸ m ^ (k + 1)) →+ (LaurentPolynomialZ d ⧸ m ^ k) :=
      (Ideal.Quotient.factor hle).toAddMonoidHom
    have hker : Finite q.ker := by
      have hfg_mk : (m ^ k).FG := IsNoetherian.noetherian (m ^ k)
      obtain ⟨s, hs⟩ := hfg_mk
      let pick : (LaurentPolynomialZ d ⧸ m) → LaurentPolynomialZ d :=
        Function.surjInv Ideal.Quotient.mk_surjective
      have hpick : ∀ c, Ideal.Quotient.mk m (pick c) = c :=
        Function.surjInv_eq Ideal.Quotient.mk_surjective
      let ψ : (s → (LaurentPolynomialZ d ⧸ m)) → q.ker := fun c ↦
        ⟨Ideal.Quotient.mk (m ^ (k + 1)) (∑ a : s, pick (c a) * a.1), by
          rw [AddMonoidHom.mem_ker]
          change Ideal.Quotient.mk (m ^ k) (∑ a : s, pick (c a) * a.1) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          refine Submodule.sum_mem _ fun a _ ↦ ?_
          exact (m ^ k).mul_mem_left _ (hs ▸ Ideal.subset_span a.2)⟩
      have hsurj : Function.Surjective ψ := fun ⟨z, hz⟩ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [AddMonoidHom.mem_ker] at hz
        have hxm : x ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hz
        rw [← hs] at hxm
        have hxm' : x ∈ Submodule.span (LaurentPolynomialZ d) (s : Set (LaurentPolynomialZ d)) :=
          hxm
        rw [Submodule.mem_span_set] at hxm'
        obtain ⟨f, hf_supp, hfx⟩ := hxm'
        refine ⟨fun a ↦ Ideal.Quotient.mk m (f a.1), Subtype.ext ?_⟩
        change Ideal.Quotient.mk (m ^ (k + 1)) (∑ a : s, pick (Ideal.Quotient.mk m (f a.1)) * a.1) =
          Ideal.Quotient.mk (m ^ (k + 1)) x
        rw [Ideal.Quotient.eq, ← hfx, Finsupp.sum,
          Finset.sum_subset (fun a ha ↦ Finset.mem_coe.mp (hf_supp ha))
            (fun a _ ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, zero_smul]),
          ← Finset.sum_attach s, show (∑ a : s, pick (Ideal.Quotient.mk m (f a.1)) * a.1) =
            ∑ a ∈ s.attach, pick (Ideal.Quotient.mk m (f a.1)) * a.1 from rfl,
          ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun a _ ↦ ?_
        have hdiff : pick (Ideal.Quotient.mk m (f a.1)) - f a.1 ∈ m := by
          rw [← Ideal.Quotient.eq, hpick]
        have ha_mem : a.1 ∈ m ^ k := hs ▸ Ideal.subset_span a.2
        have hmul : (pick (Ideal.Quotient.mk m (f a.1)) - f a.1) * a.1 ∈ m ^ (k + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul hdiff ha_mem
        simpa [sub_mul, smul_eq_mul] using hmul
      exact Finite.of_surjective ψ hsurj
    exact finite_of_addMonoidHom_finite_ker_range q hker inferInstance

end FiniteQuotients

/-! ### Section 2: `DualChar` Module and Krull Intersection Periodic-Point Density -/

section DualCharModule

/-- Additive wrapper around `PontryaginDual X` equipped with the canonical
`LaurentPolynomialZ d`-module structure induced by `PontryaginDual.laurentDualMul`. -/
@[ext]
structure DualChar (d : ℕ) (X : Type*) [CommGroup X] [TopologicalSpace X] : Type _ where
  /-- Wrap a continuous character as an element of `DualChar d X`. -/
  ofChar ::
  /-- Unwrap an element of `DualChar d X` to `PontryaginDual X`. -/
  toChar : PontryaginDual X

namespace DualChar

variable {d : ℕ} {X : Type*} [CommGroup X] [TopologicalSpace X]

@[simp] lemma toChar_ofChar (χ : PontryaginDual X) : toChar (ofChar (d := d) χ) = χ := rfl

@[simp] lemma ofChar_toChar (x : DualChar d X) : ofChar (toChar x) = x := rfl

lemma toChar_injective : Function.Injective (toChar (d := d) (X := X)) :=
  fun _ _ h ↦ DualChar.ext h

noncomputable instance instAddCommGroup : AddCommGroup (DualChar d X) where
  zero := ofChar 1
  add x y := ofChar (x.toChar * y.toChar)
  neg x := ofChar x.toChar⁻¹
  sub x y := ofChar (x.toChar / y.toChar)
  nsmul n x := ofChar (x.toChar ^ n)
  zsmul n x := ofChar (x.toChar ^ n)
  add_assoc a b c := DualChar.ext (mul_assoc _ _ _)
  zero_add a := DualChar.ext (one_mul _)
  add_zero a := DualChar.ext (mul_one _)
  add_comm a b := DualChar.ext (mul_comm _ _)
  neg_add_cancel a := DualChar.ext (inv_mul_cancel _)
  sub_eq_add_neg a b := DualChar.ext (div_eq_mul_inv _ _)
  nsmul_zero a := DualChar.ext (pow_zero _)
  nsmul_succ n a := DualChar.ext (by
    change a.toChar ^ (n + 1) = a.toChar ^ n * a.toChar
    rw [pow_succ])
  zsmul_zero' a := DualChar.ext (zpow_zero _)
  zsmul_succ' n a := DualChar.ext (by
    change a.toChar ^ ((n : ℤ) + 1) = a.toChar ^ (n : ℤ) * a.toChar
    rw [zpow_add, zpow_one])
  zsmul_neg' n a := DualChar.ext (zpow_negSucc _ n)

@[simp] lemma toChar_zero : toChar (0 : DualChar d X) = 1 := rfl

@[simp] lemma toChar_add (x y : DualChar d X) : toChar (x + y) = toChar x * toChar y := rfl

@[simp] lemma toChar_neg (x : DualChar d X) : toChar (-x) = (toChar x)⁻¹ := rfl

@[simp] lemma toChar_sub (x y : DualChar d X) : toChar (x - y) = toChar x / toChar y := rfl

@[simp] lemma ofChar_one : ofChar (d := d) (1 : PontryaginDual X) = 0 := rfl

@[simp] lemma ofChar_mul (χ ψ : PontryaginDual X) :
    ofChar (d := d) (χ * ψ) = ofChar χ + ofChar ψ := rfl

@[simp] lemma ofChar_inv (χ : PontryaginDual X) :
    ofChar (d := d) χ⁻¹ = -ofChar χ := rfl

@[simp] lemma toChar_nsmul (n : ℕ) (x : DualChar d X) : toChar (n • x) = (toChar x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, one_nsmul, toChar_add, ih, pow_succ]

@[simp] lemma toChar_zsmul (n : ℤ) (x : DualChar d X) : toChar (n • x) = (toChar x) ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_zsmul, one_zsmul, toChar_add, ih, zpow_add, zpow_one]
  | pred n ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, toChar_add, toChar_neg, ih,
      zpow_add, zpow_neg_one]

noncomputable instance instModule [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X] :
    Module (LaurentPolynomialZ d) (DualChar d X) where
  smul f x := ofChar (PontryaginDual.laurentDualMul f x.toChar)
  one_smul x := DualChar.ext (PontryaginDual.laurentDualMul_one x.toChar)
  mul_smul f g x := DualChar.ext (PontryaginDual.laurentDualMul_mul f g x.toChar)
  smul_zero f := DualChar.ext (PontryaginDual.laurentDualMul_map_one f)
  smul_add f x y := DualChar.ext (PontryaginDual.laurentDualMul_mul_right f x.toChar y.toChar)
  add_smul f g x := DualChar.ext (PontryaginDual.laurentDualMul_add f g x.toChar)
  zero_smul x := DualChar.ext (PontryaginDual.laurentDualMul_zero x.toChar)

@[simp] lemma toChar_smul [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (f : LaurentPolynomialZ d) (x : DualChar d X) :
    toChar (f • x) = PontryaginDual.laurentDualMul f (toChar x) := rfl

end DualChar

/-- Dual-annihilator theorem on a compact Hausdorff abelian group $X$: if a character $\chi$
vanishes on every $x \in X$ that annihilates a subgroup $S \le \widehat{X}$, then $\chi \in S$. -/
theorem mem_subgroup_of_forall_ann_eq_one {X : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    (S : Subgroup (PontryaginDual X)) (χ : PontryaginDual X)
    (hχ : ∀ x : X, (∀ ψ ∈ S, ψ x = 1) → χ x = 1) : χ ∈ S := by
  by_contra hnot
  let Q := PontryaginDual X ⧸ S
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have hne : (QuotientGroup.mk χ : Q) ≠ 1 := by
    intro heq
    exact hnot ((QuotientGroup.eq_one_iff χ).mp heq)
  have h1 : PontryaginDual.evalContinuousMulEquivOfDiscrete Q (QuotientGroup.mk χ) ≠ 1 := by
    intro heq
    exact hne ((PontryaginDual.evalContinuousMulEquivOfDiscrete Q).injective
      (heq.trans (map_one _).symm))
  have hex : ∃ α : PontryaginDual Q, α (QuotientGroup.mk χ) ≠ 1 := by
    by_contra hall; push Not at hall
    exact h1 (PontryaginDual.ext fun α ↦ by
      rw [PontryaginDual.evalContinuousMulEquivOfDiscrete_apply, PontryaginDual.one_apply]
      exact hall α)
  obtain ⟨α, hα⟩ := hex
  let β : PontryaginDual (PontryaginDual X) :=
    { toFun := fun ψ ↦ α (QuotientGroup.mk ψ)
      map_one' := map_one α
      map_mul' := fun ψ₁ ψ₂ ↦ by rw [QuotientGroup.mk_mul, map_mul]
      continuous_toFun := continuous_of_discreteTopology }
  let x : X := (PontryaginDual.evalContinuousMulEquiv X).symm β
  have hx_eval : ∀ ψ : PontryaginDual X, ψ x = β ψ := fun ψ ↦ by
    have h := congrArg (fun γ : PontryaginDual (PontryaginDual X) ↦ γ ψ)
      ((PontryaginDual.evalContinuousMulEquiv X).apply_symm_apply β)
    rwa [PontryaginDual.evalContinuousMulEquiv_apply] at h
  have hx_ann : ∀ ψ ∈ S, ψ x = 1 := fun ψ hψ ↦ by
    rw [hx_eval ψ]
    change α (QuotientGroup.mk ψ) = 1
    rw [(QuotientGroup.eq_one_iff ψ).mpr hψ, map_one]
  exact hα ((hx_eval χ).symm.trans (hχ x hx_ann))

/-- The subgroup $(N \mathbb{Z})^d \le \mathrm{Multiplicative}(\mathrm{Fin}\, d \to \mathbb{Z})$
of $N$-th powers. -/
def powSubgroup (d N : ℕ) : Subgroup (Multiplicative (Fin d → ℤ)) where
  carrier := {g | ∀ i : Fin d, (N : ℤ) ∣ Multiplicative.toAdd g i}
  one_mem' i := by simp
  mul_mem' ha hb i := by
    simpa [toAdd_mul] using dvd_add (ha i) (hb i)
  inv_mem' ha i := by
    simpa [toAdd_inv] using dvd_neg.mpr (ha i)

lemma mem_powSubgroup {d N : ℕ} {g : Multiplicative (Fin d → ℤ)} :
    g ∈ powSubgroup d N ↔ ∀ i : Fin d, (N : ℤ) ∣ Multiplicative.toAdd g i := Iff.rfl

lemma finiteIndex_powSubgroup (d N : ℕ) (hN : 0 < N) :
    (powSubgroup d N).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  let φ : (Fin d → Fin N) → (Multiplicative (Fin d → ℤ) ⧸ powSubgroup d N) :=
    fun r ↦ QuotientGroup.mk (Multiplicative.ofAdd fun i ↦ (r i : ℤ))
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let r : Fin d → Fin N := fun i ↦
      ⟨(Multiplicative.toAdd g i % (N : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (Multiplicative.toAdd g i) (Int.natCast_pos.mpr hN)
        have hnn := Int.emod_nonneg (Multiplicative.toAdd g i) (Int.natCast_ne_zero.mpr hN.ne')
        omega⟩
    refine ⟨r, ?_⟩
    rw [QuotientGroup.eq]
    intro i
    have hnn : 0 ≤ Multiplicative.toAdd g i % (N : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN.ne')
    have hmod : (((Multiplicative.toAdd g i % (N : ℤ)).toNat : ℕ) : ℤ) =
        Multiplicative.toAdd g i % (N : ℤ) := Int.toNat_of_nonneg hnn
    have hval : Multiplicative.toAdd ((Multiplicative.ofAdd fun j ↦ (r j : ℤ))⁻¹ * g) i =
        Multiplicative.toAdd g i - Multiplicative.toAdd g i % (N : ℤ) := by
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply, r, hmod]
      ring
    rw [hval]
    exact ⟨Multiplicative.toAdd g i / (N : ℤ), by
      have := Int.mul_ediv_add_emod (Multiplicative.toAdd g i) (N : ℤ); linarith⟩
  exact Finite.of_surjective φ hsurj

lemma mem_fixedBySubgroup_powSubgroup_iff {d N : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] {x : X} :
    x ∈ Dynamics.fixedBySubgroup (powSubgroup d N) X ↔
      ∀ i : Fin d, Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)) • x = x := by
  constructor
  · intro hx i
    refine hx _ fun j ↦ ?_
    simp only [toAdd_ofAdd, Pi.single_apply]
    split_ifs <;> simp
  · intro hgen g hg
    have hsum : g = ∏ i : Fin d,
        (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ))) ^
          (Multiplicative.toAdd g i / (N : ℤ)) := by
      apply Multiplicative.toAdd.injective
      ext j
      rw [toAdd_prod, Finset.sum_apply]
      have hterm : ∀ i : Fin d,
          Multiplicative.toAdd
            ((Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ))) ^
              (Multiplicative.toAdd g i / (N : ℤ))) j =
            if j = i then Multiplicative.toAdd g i else 0 := fun i ↦ by
        rw [toAdd_zpow, toAdd_ofAdd, Pi.smul_apply, zsmul_eq_mul, Pi.single_apply]
        split_ifs with hji
        · subst hji
          exact Int.ediv_mul_cancel (hg j)
        · simp
      simp [hterm]
    rw [hsum]
    have hfix_zpow : ∀ (a : Multiplicative (Fin d → ℤ)) (k : ℤ),
        a • x = x → a ^ k • x = x := fun a k ha ↦ by
      have hinv : a⁻¹ • x = x := by rw [← ha, inv_smul_smul, ha]
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, ha, ih]
      | pred k ih => rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    have hprod : ∀ s : Finset (Fin d),
        (∏ i ∈ s, (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ))) ^
          (Multiplicative.toAdd g i / (N : ℤ))) • x = x := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, mul_smul, ih]
        exact hfix_zpow _ _ (hgen a)
    exact hprod Finset.univ

/-- The ideal $(u_1^N - 1, \dots, u_d^N - 1) \triangleleft R_d$. -/
noncomputable def powIdeal (d N : ℕ) : Ideal (LaurentPolynomialZ d) :=
  Ideal.span (Set.range fun i : Fin d ↦
    LaurentPolynomialZ.uMonomial d (Pi.single i (N : ℤ)) - 1)

lemma powIdeal_def (d N : ℕ) :
    powIdeal d N = Ideal.span (Set.range fun i : Fin d ↦
      LaurentPolynomialZ.uMonomial d (Pi.single i (N : ℤ)) - 1) := by
  unfold powIdeal; rfl

lemma mem_powIdeal_smul_of_eq_one_on_fixed {d N : ℕ} {X : Type*} [CommGroup X]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (χ : DualChar d X)
    (hχ : ∀ x ∈ Dynamics.fixedBySubgroup (powSubgroup d N) X, DualChar.toChar χ x = 1) :
    χ ∈ powIdeal d N • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d X)) := by
  let M_sub : Submodule (LaurentPolynomialZ d) (DualChar d X) := powIdeal d N • ⊤
  let S : Subgroup (PontryaginDual X) :=
    { carrier := {ψ | DualChar.ofChar (d := d) ψ ∈ M_sub}
      one_mem' := by
        change DualChar.ofChar (d := d) 1 ∈ M_sub
        rw [DualChar.ofChar_one]; exact M_sub.zero_mem
      mul_mem' := fun ha hb ↦ by
        change DualChar.ofChar (d := d) (_ * _) ∈ M_sub
        rw [DualChar.ofChar_mul]; exact M_sub.add_mem ha hb
      inv_mem' := fun ha ↦ by
        change DualChar.ofChar (d := d) _⁻¹ ∈ M_sub
        rw [DualChar.ofChar_inv]; exact M_sub.neg_mem ha }
  change DualChar.toChar χ ∈ S
  refine mem_subgroup_of_forall_ann_eq_one S (DualChar.toChar χ) fun x hx ↦ hχ x ?_
  rw [mem_fixedBySubgroup_powSubgroup_iff]
  intro i
  have hinv_eq :
      (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)))⁻¹ • x = x := by
    by_contra hne
    have hdiv :
        ((Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)))⁻¹ • x) *
          x⁻¹ ≠ 1 :=
      fun h ↦ hne (mul_inv_eq_one.mp h)
    obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_ne_one hdiv
    let f : LaurentPolynomialZ d :=
      LaurentPolynomialZ.uMonomial d (Pi.single i (N : ℤ)) - 1
    have hf : f ∈ powIdeal d N := Ideal.subset_span ⟨i, rfl⟩
    have hmem : DualChar.toChar (f • DualChar.ofChar (d := d) ψ) ∈ S :=
      Submodule.smul_mem_smul hf Submodule.mem_top
    have heval := hx _ hmem
    have hcalc : DualChar.toChar (f • DualChar.ofChar (d := d) ψ) x =
        ψ (((Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)))⁻¹ • x) *
          x⁻¹) := by
      rw [DualChar.toChar_smul, DualChar.toChar_ofChar]
      dsimp only [f]
      rw [sub_eq_add_neg, PontryaginDual.laurentDualMul_add,
        PontryaginDual.laurentDualMul_uMonomial]
      have hneg1 : PontryaginDual.laurentDualMul (-1 : LaurentPolynomialZ d) ψ = ψ⁻¹ := by
        have h := PontryaginDual.laurentDualMul_add (1 : LaurentPolynomialZ d) (-1) ψ
        rw [add_neg_cancel, PontryaginDual.laurentDualMul_zero,
          PontryaginDual.laurentDualMul_one] at h
        exact eq_inv_of_mul_eq_one_right h.symm
      rw [hneg1, PontryaginDual.mul_apply, PontryaginDual.precompSMul_apply,
        PontryaginDual.inv_apply, map_mul, map_inv]
    exact hψ (hcalc.symm.trans heval)
  calc Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)) • x
      = Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)) •
          ((Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (N : ℤ)))⁻¹ • x) := by
        rw [hinv_eq]
    _ = x := smul_inv_smul _ x

private lemma eq_zero_of_forall_maximal_pow_smul {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : M)
    (hx : ∀ (m : Ideal R) [m.IsMaximal] (k : ℕ), x ∈ m ^ k • (⊤ : Submodule R M)) : x = 0 := by
  classical
  let Ann : Ideal R :=
    { carrier := {r : R | r • x = 0}
      add_mem' := fun ha hb ↦ by change (_ + _) • x = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul R x
      smul_mem' := fun c r hr ↦ by change (c * r) • x = 0; rw [mul_smul, hr, smul_zero] }
  by_contra hx0
  have hAnn_ne : Ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ann := htop ▸ Submodule.mem_top
    exact hx0 (by simpa [Ann] using h1)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal Ann hAnn_ne
  let S : Submonoid R := m.primeCompl
  let Rm := Localization.AtPrime m
  let Mm := LocalizedModule S M
  have hnoeth_Rm : IsNoetherianRing Rm := IsLocalization.isNoetherianRing S Rm inferInstance
  have hfg_Mm : Module.Finite Rm Mm := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    refine ⟨⟨s.image (fun y ↦ LocalizedModule.mk y 1), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    induction z using LocalizedModule.induction_on with
    | h y t =>
      have hy : y ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
      have hmk : LocalizedModule.mk y t =
          (Localization.mk (1 : R) t : Rm) • LocalizedModule.mk y (1 : S) := by
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [hmk]
      refine Submodule.smul_mem _ _ ?_
      rw [Submodule.mem_span_set] at hy
      obtain ⟨f, hf_supp, rfl⟩ := hy
      rw [Finsupp.sum]
      have hsum_mk : ∀ (u : Finset M),
          LocalizedModule.mk (∑ a ∈ u, f a • a) (1 : S) =
            ∑ a ∈ u, (algebraMap R Rm (f a)) • LocalizedModule.mk a (1 : S) := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have h1 : LocalizedModule.mk (f a • a) (1 : S) =
              (algebraMap R Rm (f a)) • LocalizedModule.mk a (1 : S) := by
            rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, mul_one]
          rw [← h1, LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
      rw [hsum_mk]
      refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp (hf_supp ha)))))
  let mm : Ideal Rm := IsLocalRing.maximalIdeal Rm
  have hbot : (⨅ k : ℕ, mm ^ k • (⊤ : Submodule Rm Mm)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing mm (IsLocalRing.maximalIdeal.isMaximal Rm).ne_top
  have hmem_iInf : LocalizedModule.mk x 1 ∈ ⨅ k : ℕ, mm ^ k • (⊤ : Submodule Rm Mm) := by
    rw [Submodule.mem_iInf]
    intro k
    have hxk := hx m k
    have hpow_eq : (m ^ k).map (algebraMap R Rm) = mm ^ k := by
      rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal m Rm]
    have hsub : ∀ z ∈ m ^ k • (⊤ : Submodule R M),
        LocalizedModule.mk z (1 : S) ∈ mm ^ k • (⊤ : Submodule Rm Mm) := fun z hz ↦ by
      refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
      · have hrm : algebraMap R Rm r ∈ mm ^ k := hpow_eq ▸ Ideal.mem_map_of_mem _ hr
        have heq : LocalizedModule.mk (r • y) (1 : S) =
            (algebraMap R Rm r) • LocalizedModule.mk y (1 : S) := by
          rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, mul_one]
        rw [heq]
        exact Submodule.smul_mem_smul hrm Submodule.mem_top
      · have hadd : LocalizedModule.mk (a + b) (1 : S) =
            LocalizedModule.mk a (1 : S) + LocalizedModule.mk b (1 : S) := by
          rw [LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
        rw [hadd]
        exact Submodule.add_mem _ ha hb
    exact hsub x hxk
  rw [hbot, Submodule.mem_bot] at hmem_iInf
  have hzero : LocalizedModule.mk x (1 : S) = LocalizedModule.mk (0 : M) (1 : S) :=
    hmem_iInf.trans (LocalizedModule.zero_mk 1).symm
  rw [LocalizedModule.mk_eq] at hzero
  obtain ⟨u, hu⟩ := hzero
  simp only [one_smul, smul_zero] at hu
  exact u.2 (hle hu)

/-- **Abelian Kitchens--Schmidt periodic-point density theorem** (Kitchens--Schmidt 1989; Schmidt
1995, Theorem 5.7): every compact Hausdorff abelian group $X$ equipped with a continuous
$\mathbb{Z}^d$-action by group automorphisms whose Pontryagin dual $\widehat{X}$ is finitely
generated over $R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$ has dense $\mathbb{Z}^d$-periodic
points. -/
theorem dense_periodicPts_zd_of_fg_dual (d : ℕ) (X : Type*) [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    [Module.Finite (LaurentPolynomialZ d) (DualChar d X)] :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) X) := by
  classical
  have hnoeth : IsNoetherianRing (LaurentPolynomialZ d) := LaurentPolynomialZ.isNoetherianRing d
  let P : Subgroup X :=
    { carrier := Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) X
      one_mem' := by
        rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
        exact ⟨⊤, inferInstance, fun g _ ↦ smul_one g⟩
      mul_mem' := fun {a b} ha hb ↦ by
        rw [Dynamics.mem_periodicPts,
          Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at ha hb ⊢
        obtain ⟨H₁, hH₁, ha'⟩ := ha
        obtain ⟨H₂, hH₂, hb'⟩ := hb
        refine ⟨H₁ ⊓ H₂, inferInstance, fun g hg ↦ ?_⟩
        rw [smul_mul', ha' g hg.1, hb' g hg.2]
      inv_mem' := fun {a} ha ↦ by
        rw [Dynamics.mem_periodicPts,
          Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at ha ⊢
        obtain ⟨H, hH, ha'⟩ := ha
        exact ⟨H, hH, fun g hg ↦ by rw [smul_inv', ha' g hg]⟩ }
  let Pbar : Subgroup X := P.topologicalClosure
  change ∀ x : X, x ∈ closure (P : Set X)
  suffices htop : Pbar = ⊤ by
    intro x
    have hx : x ∈ Pbar := htop ▸ Subgroup.mem_top x
    exact hx
  by_contra hne
  have : IsClosed (Pbar : Set X) := P.isClosed_topologicalClosure
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ Pbar := by
    by_contra hall; push Not at hall
    exact hne (Subgroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
  have hqne : (QuotientGroup.mk x₀ : X ⧸ Pbar) ≠ 1 := fun h ↦
    hx₀ ((QuotientGroup.eq_one_iff x₀).mp h)
  obtain ⟨η, hη⟩ := PontryaginDual.exists_apply_ne_one hqne
  let χ : DualChar d X := DualChar.ofChar
    { toFun := fun x ↦ η (QuotientGroup.mk x)
      map_one' := map_one η
      map_mul' := fun a b ↦ by rw [QuotientGroup.mk_mul, map_mul]
      continuous_toFun := η.continuous.comp continuous_quot_mk }
  have hχ_ne : χ ≠ 0 := by
    intro h0
    have := congrArg (fun c : DualChar d X ↦ DualChar.toChar c x₀) h0
    simp only [DualChar.toChar_zero] at this
    exact hη this
  have hχ_zero : χ = 0 := eq_zero_of_forall_maximal_pow_smul χ fun m _ k ↦ by
    have hfin : Finite (LaurentPolynomialZ d ⧸ m ^ k) :=
      finite_quotient_pow_maximal_laurentPolynomialZ d m k
    let _ : Fintype (LaurentPolynomialZ d ⧸ m ^ k)ˣ := Fintype.ofFinite _
    let N : ℕ := Fintype.card (LaurentPolynomialZ d ⧸ m ^ k)ˣ
    have hN_pos : 0 < N := Fintype.card_pos
    have hle : powIdeal d N ≤ m ^ k := by
      rw [powIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      let u : (LaurentPolynomialZ d)ˣ := LaurentPolynomialZ.uMonomialUnit d (Pi.single i (1 : ℤ))
      let ubar : (LaurentPolynomialZ d ⧸ m ^ k)ˣ :=
        Units.map (Ideal.Quotient.mk (m ^ k)).toMonoidHom u
      have hpow_eq : LaurentPolynomialZ.uMonomial d (Pi.single i (N : ℤ)) =
          (u : LaurentPolynomialZ d) ^ N := by
        change LaurentPolynomialZ.uMonomial d (Pi.single i (N : ℤ)) =
          (LaurentPolynomialZ.uMonomial d (Pi.single i (1 : ℤ))) ^ N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← ih, LaurentPolynomialZ.uMonomial_mul]
          congr 1; ext j
          simp only [Pi.add_apply, Pi.single_apply]
          split_ifs <;> omega
      rw [hpow_eq, map_pow]
      have hord : ubar ^ N = 1 := pow_card_eq_one (x := ubar)
      exact congrArg Units.val hord
    have hχ_fix : ∀ x ∈ Dynamics.fixedBySubgroup (powSubgroup d N) X, DualChar.toChar χ x = 1 := by
      intro x hx
      have hper : x ∈ P := by
        rw [show x ∈ P ↔ Dynamics.IsPeriodicPt (Multiplicative (Fin d → ℤ)) x from Iff.rfl]
        rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
        exact ⟨powSubgroup d N, finiteIndex_powSubgroup d N hN_pos, hx⟩
      have hmem : x ∈ Pbar := subset_closure hper
      change η (QuotientGroup.mk x) = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hmem, map_one]
    have hmem_pow := mem_powIdeal_smul_of_eq_one_on_fixed χ hχ_fix
    exact Submodule.smul_mono_left hle hmem_pow
  exact hχ_ne hχ_zero

end DualCharModule

/-! ### Section 3: Uniform Expansivity Implies Finitely Generated Dual -/

section ExpansiveFG

/-- Every compact Hausdorff abelian group equipped with a continuous uniformly expansive
$\mathbb{Z}^d$-action by group automorphisms has a finitely generated Pontryagin dual over
$R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$. -/
theorem fg_dual_of_isUniformlyExpansive (d : ℕ) (X : Type*) [CommGroup X] [UniformSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    Module.Finite (LaurentPolynomialZ d) (DualChar d X) := by
  classical
  obtain ⟨U, hU, hsep⟩ := hexp
  obtain ⟨V, hVU, hV_open, h1V⟩ := _root_.mem_nhds_iff.mp (mem_nhds_right (1 : X) hU)
  have hVc : IsCompact (Vᶜ : Set X) := hV_open.isClosed_compl.isCompact
  have hcov : (Vᶜ : Set X) ⊆ ⋃ χ : PontryaginDual X, {x : X | χ x ≠ 1} := fun x hx ↦ by
    have hx1 : x ≠ 1 := fun h ↦ hx (h ▸ h1V)
    obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one hx1
    exact Set.mem_iUnion.mpr ⟨χ, hχ⟩
  obtain ⟨s, hs_cov⟩ := hVc.elim_finite_subcover (fun χ : PontryaginDual X ↦ {x : X | χ x ≠ 1})
    (fun χ ↦ isOpen_ne.preimage χ.continuous) hcov
  refine ⟨⟨s.image (DualChar.ofChar (d := d)), ?_⟩⟩
  let M0 : Submodule (LaurentPolynomialZ d) (DualChar d X) :=
    Submodule.span (LaurentPolynomialZ d) (s.image (DualChar.ofChar (d := d)) : Set (DualChar d X))
  rw [eq_top_iff]
  intro η _
  let S : Subgroup (PontryaginDual X) :=
    { carrier := {ψ | DualChar.ofChar (d := d) ψ ∈ M0}
      one_mem' := by
        change DualChar.ofChar (d := d) 1 ∈ M0
        rw [DualChar.ofChar_one]; exact M0.zero_mem
      mul_mem' := fun ha hb ↦ by
        change DualChar.ofChar (d := d) (_ * _) ∈ M0
        rw [DualChar.ofChar_mul]; exact M0.add_mem ha hb
      inv_mem' := fun ha ↦ by
        change DualChar.ofChar (d := d) _⁻¹ ∈ M0
        rw [DualChar.ofChar_inv]; exact M0.neg_mem ha }
  change DualChar.toChar η ∈ S
  refine mem_subgroup_of_forall_ann_eq_one S (DualChar.toChar η) fun x hx ↦ ?_
  have hx1 : x = 1 := hsep x 1 fun g ↦ by
    rw [smul_one]
    refine hVU ?_
    by_contra hnotV
    have hmem := hs_cov hnotV
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨χ, hχs, hχne⟩ := hmem
    have hsmul_mem : DualChar.toChar (LaurentPolynomialZ.uMonomial d (-Multiplicative.toAdd g) •
        DualChar.ofChar (d := d) χ) ∈ S :=
      M0.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hχs)))
    have heval := hx _ hsmul_mem
    rw [DualChar.toChar_smul, PontryaginDual.laurentDualMul_uMonomial,
      PontryaginDual.precompSMul_apply] at heval
    have hinv : (Multiplicative.ofAdd (-Multiplicative.toAdd g))⁻¹ = g := by
      apply Multiplicative.toAdd.injective; simp
    rw [hinv] at heval
    exact hχne heval
  rw [hx1, map_one]

end ExpansiveFG

end PaperLib.Dynamics.Topological
