module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hasse-Invariant Overconvergence

This module develops two reusable $p$-adic overconvergence tools:

1. **Hasse-kernel annihilation**: if $R / (\pi)$ is Noetherian, multiplication by $\varphi(\pi)$ on
   $S$ is injective, and $\ker(R/(\pi) \to S/(\varphi(\pi)))$ is $h$-power torsion, then a uniform
   power $h^{k M}$ kills $\ker(R/(\pi^k) \to S/(\varphi(\pi)^k))$ for every $k \in \mathbb{N}$
   (with an `IsLocalization.Away` specialization).
2. **Banach Hasse-interpolation**: for a family of ultrametric submultiplicative seminorms with
   lattice-gauge bounds and $\|h^{-1}\|_s \to 1$, bounds on $\|x\|_\infty$ and $\|x\|_r$
   interpolate to $\|x\|_s \le p^{c - \delta k}$ for any $\delta < 1$.

## Main declarations

- `Padic.exists_hasse_pow_mul_mem_pow_span`,
  `Padic.exists_hasse_pow_mul_mem_pow_span_of_isLocalization_away`.
- `Padic.unitBallSubring`, `Padic.unitBallSubring_def`, `Padic.mem_unitBallSubring_iff`,
  `Padic.exists_seminorm_le_of_seminorm_infty_le`,
  `Padic.exists_seminorm_le_of_seminorm_infty_le_of_tendsto`.
- `Padic.exists_hasse_pow_mul_mem_pow_span_padicInt_poly_witness`,
  `Padic.unitBallSubring_padic_witness`.
-/

public section

open Filter Topology

namespace Padic

section KernelKilledByHasse

/-- **Hasse-kernel algebraic theorem**.
Let `φ : R →+* S` be a ring homomorphism and `π, h : R`. Suppose `R ⧸ Ideal.span {π}` is
Noetherian, every element of `ker(R / (π) → S / (φ π))` is killed by a power of `h`, and
multiplication by `φ π` on `S` is injective. Then there exists a uniform exponent `M : ℕ` such
that `h ^ (k * M)` annihilates `ker(R / (π ^ k) → S / (φ π ^ k))` for every `k : ℕ`. -/
theorem exists_hasse_pow_mul_mem_pow_span {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (π h : R)
    [IsNoetherianRing (R ⧸ Ideal.span ({π} : Set R))]
    (hker : ∀ x : R, φ x ∈ Ideal.span ({φ π} : Set S) →
      ∃ n : ℕ, h ^ n * x ∈ Ideal.span ({π} : Set R))
    (hreg : ∀ y : S, φ π * y = 0 → y = 0) :
    ∃ M : ℕ, ∀ (k : ℕ) (x : R),
      φ x ∈ Ideal.span ({φ π ^ k} : Set S) →
      h ^ (k * M) * x ∈ Ideal.span ({π ^ k} : Set R) := by
  classical
  let q : R →+* R ⧸ Ideal.span ({π} : Set R) := Ideal.Quotient.mk (Ideal.span ({π} : Set R))
  let I : Ideal (R ⧸ Ideal.span ({π} : Set R)) := ((Ideal.span ({φ π} : Set S)).comap φ).map q
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hex : ∀ a : R ⧸ Ideal.span ({π} : Set R), a ∈ I → ∃ n : ℕ, q h ^ n * a = 0 := fun a ha ↦ by
    obtain ⟨x, hxJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp ha
    obtain ⟨n, hn⟩ := hker x hxJ
    exact ⟨n, by rw [← map_pow, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  let expOf : (R ⧸ Ideal.span ({π} : Set R)) → ℕ :=
    fun a ↦ if ha : a ∈ I then (hex a ha).choose else 0
  let M : ℕ := s.sup expOf
  have hM_gen : ∀ a ∈ s, q h ^ M * a = 0 := fun a has ↦ by
    have haI : a ∈ I := by rw [← hs]; exact Ideal.subset_span has
    have hle : expOf a ≤ M := Finset.le_sup (f := expOf) has
    have hspec : q h ^ expOf a * a = 0 := by
      simp only [expOf, haI, ↓reduceDIte]
      exact (hex a haI).choose_spec
    rw [(Nat.sub_add_cancel hle).symm, pow_add, mul_assoc, hspec, mul_zero]
  have hM_I : ∀ a ∈ I, q h ^ M * a = 0 := fun a ha ↦ by
    rw [← hs] at ha
    let ann : Ideal (R ⧸ Ideal.span ({π} : Set R)) :=
      { carrier := {y | q h ^ M * y = 0}
        add_mem' := fun {x y} hx hy ↦ by
          change q h ^ M * (x + y) = 0; rw [mul_add, hx, hy, add_zero]
        zero_mem' := mul_zero _
        smul_mem' := fun c {y} hy ↦ by
          change q h ^ M * (c * y) = 0; rw [mul_left_comm, hy, mul_zero] }
    have hsub : (s : Set (R ⧸ Ideal.span ({π} : Set R))) ⊆ ann := fun a has ↦ hM_gen a has
    exact Ideal.span_le.mpr hsub ha
  have hstep1 : ∀ x : R, φ x ∈ Ideal.span ({φ π} : Set S) →
      h ^ M * x ∈ Ideal.span ({π} : Set R) := fun x hx ↦ by
    have h0 : q h ^ M * q x = 0 := hM_I (q x) (Ideal.mem_map_of_mem q hx)
    rw [← map_pow, ← map_mul] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  refine ⟨M, fun k ↦ ?_⟩
  induction k with
  | zero => intro x _; simp [Ideal.span_singleton_one]
  | succ k ih =>
    intro x hx
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hx
    have hx1 : φ x ∈ Ideal.span ({φ π} : Set S) :=
      Ideal.mem_span_singleton.mpr ⟨φ π ^ k * t, by rw [ht, pow_succ']; ring⟩
    obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton.mp (hstep1 x hx1)
    have hφx' : φ x' ∈ Ideal.span ({φ π ^ k} : Set S) :=
      Ideal.mem_span_singleton.mpr ⟨φ h ^ M * t, sub_eq_zero.mp <| hreg _ <| by
        have h1 : φ π * φ x' = φ (h ^ M * x) := by rw [hx', map_mul]
        rw [mul_sub, h1, map_mul, map_pow, ht, pow_succ']; ring⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (ih x' hφx')
    refine Ideal.mem_span_singleton.mpr ⟨u, ?_⟩
    calc
      h ^ ((k + 1) * M) * x = h ^ (k * M) * (h ^ M * x) := by
          rw [add_mul, one_mul, pow_add, mul_assoc]
      _ = π * (h ^ (k * M) * x') := by rw [hx']; ring
      _ = π ^ (k + 1) * u := by rw [hu, pow_succ', mul_assoc]

/-- `IsLocalization.Away` specialization of `exists_hasse_pow_mul_mem_pow_span`: if
`S ⧸ (φ π)` is the localization of `R ⧸ (π)` away from the image of `h`, then a uniform power
`h ^ (k * M)` kills `ker(R / (π ^ k) → S / (φ π ^ k))` for every `k : ℕ`. -/
theorem exists_hasse_pow_mul_mem_pow_span_of_isLocalization_away {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (π h : R)
    [IsNoetherianRing (R ⧸ Ideal.span ({π} : Set R))]
    [Algebra (R ⧸ Ideal.span ({π} : Set R)) (S ⧸ Ideal.span ({φ π} : Set S))]
    (hcompat : ∀ x : R,
      algebraMap (R ⧸ Ideal.span ({π} : Set R)) (S ⧸ Ideal.span ({φ π} : Set S))
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)) x) =
      Ideal.Quotient.mk (Ideal.span ({φ π} : Set S)) (φ x))
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({π} : Set R)) h)
      (S ⧸ Ideal.span ({φ π} : Set S))]
    (hreg : ∀ y : S, φ π * y = 0 → y = 0) :
    ∃ M : ℕ, ∀ (k : ℕ) (x : R),
      φ x ∈ Ideal.span ({φ π ^ k} : Set S) →
      h ^ (k * M) * x ∈ Ideal.span ({π ^ k} : Set R) := by
  refine exists_hasse_pow_mul_mem_pow_span φ π h (fun x hx ↦ ?_) hreg
  have hzero :
      algebraMap (R ⧸ Ideal.span ({π} : Set R)) (S ⧸ Ideal.span ({φ π} : Set S))
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)) x) = 0 := by
    rw [hcompat x]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨⟨c, n, rfl⟩, hc⟩ :=
    (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk (Ideal.span ({π} : Set R)) h))
      (S ⧸ Ideal.span ({φ π} : Set S)) _).mp hzero
  refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  simpa [map_mul, map_pow] using hc

end KernelKilledByHasse

section BanachHasseInterpolation

/-- The closed unit ball `{x : B | f x ≤ 1}` of a non-archimedean ring seminorm `f` with `f 1 ≤ 1`,
as a subring of `B`. -/
def unitBallSubring {B : Type*} [Ring B] (f : RingSeminorm B)
    (hf1 : f 1 ≤ 1) (hna : IsNonarchimedean f) : Subring B where
  carrier := {x : B | f x ≤ 1}
  mul_mem' {a b} ha hb :=
    (map_mul_le_mul f a b).trans
      ((mul_le_mul_of_nonneg_right ha (apply_nonneg f b)).trans (by simpa using hb))
  one_mem' := hf1
  add_mem' {a b} ha hb := (hna a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [map_neg_eq_map] using ha

theorem unitBallSubring_def {B : Type*} [Ring B] (f : RingSeminorm B)
    (hf1 : f 1 ≤ 1) (hna : IsNonarchimedean f) :
    (unitBallSubring f hf1 hna : Set B) = {x : B | f x ≤ 1} := by rfl

@[simp, grind =]
theorem mem_unitBallSubring_iff {B : Type*} [Ring B] (f : RingSeminorm B)
    (hf1 : f 1 ≤ 1) (hna : IsNonarchimedean f) (x : B) :
    x ∈ unitBallSubring f hf1 hna ↔ f x ≤ 1 := by rfl

private lemma ringSeminorm_mul_p_eq {B : Type*} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    {pInv : B} (hpInv : (p : B) * pInv = 1) {f : RingSeminorm B}
    (hfp : f (p : B) ≤ (p : ℝ)⁻¹) (hfpInv : f pInv ≤ (p : ℝ)) (x : B) :
    f ((p : B) * x) = (p : ℝ)⁻¹ * f x := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  apply le_antisymm
  · exact (map_mul_le_mul f (p : B) x).trans
      (mul_le_mul_of_nonneg_right hfp (apply_nonneg f x))
  · rw [inv_mul_le_iff₀ hp_pos]
    conv_lhs => rw [show x = pInv * ((p : B) * x) by
      rw [← mul_assoc, mul_comm pInv, hpInv, one_mul]]
    exact (map_mul_le_mul f pInv ((p : B) * x)).trans
      (mul_le_mul_of_nonneg_right hfpInv (apply_nonneg f _))

private lemma ringSeminorm_mul_pInv_eq {B : Type*} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    {pInv : B} (hpInv : (p : B) * pInv = 1) {f : RingSeminorm B}
    (hfp : f (p : B) ≤ (p : ℝ)⁻¹) (hfpInv : f pInv ≤ (p : ℝ)) (x : B) :
    f (pInv * x) = (p : ℝ) * f x := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have h1 := ringSeminorm_mul_p_eq hpInv hfp hfpInv (pInv * x)
  rw [← mul_assoc, hpInv, one_mul] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]

private lemma ringSeminorm_mul_zpow_pUnit_eq {B : Type*} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    {pInv : B} (hpInv : (p : B) * pInv = 1) {f : RingSeminorm B}
    (hfp : f (p : B) ≤ (p : ℝ)⁻¹) (hfpInv : f pInv ≤ (p : ℝ)) (z : ℤ) (x : B) :
    f (((Units.mk (p : B) pInv hpInv (by rw [mul_comm, hpInv])) ^ z : Bˣ) * x) =
      (p : ℝ) ^ (-z) * f x := by
  set u : Bˣ := Units.mk (p : B) pInv hpInv (by rw [mul_comm, hpInv])
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hpow :
        ((u ^ ((n : ℤ) + 1) : Bˣ) : B) * x = (p : B) * (((u ^ (n : ℤ) : Bˣ) : B) * x) := by
      rw [zpow_add_one, Units.val_mul]; change _ * (p : B) * x = _; ring
    rw [hpow, ringSeminorm_mul_p_eq hpInv hfp hfpInv, ih, ← mul_assoc,
      neg_add, zpow_add₀ hp0, zpow_neg_one, mul_comm ((p : ℝ) ^ _)]
  | pred n ih =>
    have hpow :
        ((u ^ (-(n : ℤ) - 1) : Bˣ) : B) * x = pInv * (((u ^ (-(n : ℤ)) : Bˣ) : B) * x) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
      change _ * pInv * x = _; ring
    rw [hpow, ringSeminorm_mul_pInv_eq hpInv hfp hfpInv, ih, ← mul_assoc]
    congr 1
    rw [neg_neg, show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by ring, zpow_add_one₀ hp0, mul_comm]

private lemma le_zpow_floor_of_mem_zpow_range {p : ℕ} [hp : Fact p.Prime] {y c : ℝ}
    (hval : y = 0 ∨ ∃ m : ℤ, y = (p : ℝ) ^ m) (hle : y ≤ (p : ℝ) ^ c) :
    y ≤ (p : ℝ) ^ (⌊c⌋ : ℤ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  rcases hval with rfl | ⟨m, rfl⟩
  · exact (zpow_pos (zero_lt_one.trans hp1) _).le
  · rw [← Real.rpow_intCast] at hle
    exact zpow_le_zpow_right₀ hp1.le (Int.le_floor.mpr ((Real.rpow_le_rpow_left_iff hp1).mp hle))

/-- **Banach Hasse-interpolation corollary**.
Let `B` be a commutative ring in which `p` and `h` are invertible, equipped with a family of ring
seminorms `N : ℕ → RingSeminorm B` bounded above by `N r` for `s ≥ r`, and a limit seminorm
`Ninf ≤ N r`, such that `N r` and `Ninf` are non-archimedean lattice-gauge seminorms taking values
in `{0} ∪ {p^z | z : ℤ}` with `N r 1 ≤ 1`, `N r p ≤ p⁻¹`, `N r pInv ≤ p`, and `N r h ≤ 1`.
If the unit-ball inclusion `B_r⁺ → B_∞⁺` satisfies the Noetherian and `h`-torsion hypotheses of
`exists_hasse_pow_mul_mem_pow_span` and `N s hInv` can be made arbitrarily close to `1` (at most
`p ^ ε` for every `ε > 0`), then for every `δ < 1` there exists `s ≥ r` such that for all
`k : ℕ`, `x : B`, and `c : ℝ`,
`Ninf x ≤ p ^ (c - k) → N r x ≤ p ^ c → N s x ≤ p ^ (c - δ * k)`. -/
theorem exists_seminorm_le_of_seminorm_infty_le {B : Type*} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    (r : ℕ) (N : ℕ → RingSeminorm B) (Ninf : RingSeminorm B)
    (h hInv pInv : B) (hhInv : h * hInv = 1) (hpInv : (p : B) * pInv = 1)
    (hr1 : N r 1 ≤ 1) (hna_r : IsNonarchimedean (N r)) (hna_inf : IsNonarchimedean Ninf)
    (hmono : ∀ s ≥ r, ∀ x : B, N s x ≤ N r x)
    (hle_inf : ∀ x : B, Ninf x ≤ N r x)
    (hp_r : N r (p : B) ≤ (p : ℝ)⁻¹) (hpInv_r : N r pInv ≤ (p : ℝ))
    (hval_r : ∀ x : B, N r x = 0 ∨ ∃ z : ℤ, N r x = (p : ℝ) ^ z)
    (hval_inf : ∀ x : B, Ninf x = 0 ∨ ∃ z : ℤ, Ninf x = (p : ℝ) ^ z)
    (hh : N r h ≤ 1)
    [IsNoetherianRing
      (unitBallSubring (N r) hr1 hna_r ⧸
        Ideal.span ({(p : unitBallSubring (N r) hr1 hna_r)} : Set _))]
    (hker : ∀ x : unitBallSubring (N r) hr1 hna_r,
      Subring.inclusion (fun y hy ↦
        (mem_unitBallSubring_iff Ninf ((hle_inf 1).trans hr1) hna_inf y).mpr
          ((hle_inf y).trans ((mem_unitBallSubring_iff (N r) hr1 hna_r y).mp hy))) x ∈
        Ideal.span ({(p : unitBallSubring Ninf ((hle_inf 1).trans hr1) hna_inf)} : Set _) →
      ∃ n : ℕ, (⟨h, (mem_unitBallSubring_iff (N r) hr1 hna_r h).mpr hh⟩ :
          unitBallSubring (N r) hr1 hna_r) ^ n * x ∈
        Ideal.span ({(p : unitBallSubring (N r) hr1 hna_r)} : Set _))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ s ≥ r, N s hInv ≤ (p : ℝ) ^ ε)
    {δ : ℝ} (hδ : δ < 1) :
    ∃ s ≥ r, ∀ (k : ℕ) (x : B) (c : ℝ),
      Ninf x ≤ (p : ℝ) ^ (c - (k : ℝ)) →
      N r x ≤ (p : ℝ) ^ c →
      N s x ≤ (p : ℝ) ^ (c - δ * (k : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  set Br := unitBallSubring (N r) hr1 hna_r
  set Binf := unitBallSubring Ninf ((hle_inf 1).trans hr1) hna_inf
  set ι : Br →+* Binf := Subring.inclusion (fun y hy ↦
    (mem_unitBallSubring_iff Ninf ((hle_inf 1).trans hr1) hna_inf y).mpr
      ((hle_inf y).trans ((mem_unitBallSubring_iff (N r) hr1 hna_r y).mp hy)))
  set h_r : Br := ⟨h, (mem_unitBallSubring_iff (N r) hr1 hna_r h).mpr hh⟩
  have hreg : ∀ y : Binf, ι (p : Br) * y = 0 → y = 0 := fun y hy ↦ Subtype.ext <| by
    have hval : (p : B) * (y : B) = 0 := by simpa [ι] using congrArg Subtype.val hy
    calc
      (y : B) = pInv * ((p : B) * (y : B)) := by rw [← mul_assoc, mul_comm pInv, hpInv, one_mul]
      _ = 0 := by rw [hval, mul_zero]
  obtain ⟨M, hM⟩ := exists_hasse_pow_mul_mem_pow_span ι (p : Br) h_r
    (fun x hx ↦ hker x (by simpa [ι] using hx)) hreg
  have hs_exists : ∃ s ≥ r, M = 0 ∨ (M ≠ 0 ∧ N s hInv ≤ (p : ℝ) ^ ((1 - δ) / (M : ℝ))) := by
    by_cases hM0 : M = 0
    · exact ⟨r, le_rfl, Or.inl hM0⟩
    · obtain ⟨s, hsr, hs⟩ :=
        hlim _ (div_pos (sub_pos.mpr hδ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)))
      exact ⟨s, hsr, Or.inr ⟨hM0, hs⟩⟩
  obtain ⟨s, hsr, hs_bound⟩ := hs_exists
  refine ⟨s, hsr, fun k x c hx_inf hx_r ↦ ?_⟩
  set z : ℤ := ⌊c⌋
  have hz_le_c : (z : ℝ) ≤ c := Int.floor_le c
  have hx_r_z : N r x ≤ (p : ℝ) ^ z := le_zpow_floor_of_mem_zpow_range (hval_r x) hx_r
  have hx_inf_z : Ninf x ≤ (p : ℝ) ^ (z - (k : ℤ)) := by
    rw [← show ⌊c - (k : ℝ)⌋ = z - (k : ℤ) by simp [z]]
    exact le_zpow_floor_of_mem_zpow_range (hval_inf x) hx_inf
  set u : Bˣ := Units.mk (p : B) pInv hpInv (by rw [mul_comm, hpInv])
  set x' : B := ((u ^ z : Bˣ) : B) * x
  have hfp_inf : Ninf (p : B) ≤ (p : ℝ)⁻¹ := (hle_inf _).trans hp_r
  have hfpInv_inf : Ninf pInv ≤ (p : ℝ) := (hle_inf _).trans hpInv_r
  have hfp_s : N s (p : B) ≤ (p : ℝ)⁻¹ := (hmono s hsr _).trans hp_r
  have hfpInv_s : N s pInv ≤ (p : ℝ) := (hmono s hsr _).trans hpInv_r
  have hx'_r : N r x' ≤ 1 := by
    rw [ringSeminorm_mul_zpow_pUnit_eq hpInv hp_r hpInv_r z x]
    exact (mul_le_mul_of_nonneg_left hx_r_z (zpow_pos hp_pos _).le).trans_eq
      (by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero z hp_pos.ne')])
  have hw_inf : Ninf (((u ^ (-(k : ℤ)) : Bˣ) : B) * x') ≤ 1 := by
    have hmul : ((u ^ (-(k : ℤ)) : Bˣ) : B) * x' = ((u ^ (z - (k : ℤ)) : Bˣ) : B) * x := by
      simp only [x', ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm (-(k : ℤ)) z,
        sub_eq_add_neg]
    rw [hmul, ringSeminorm_mul_zpow_pUnit_eq hpInv hfp_inf hfpInv_inf (z - (k : ℤ)) x]
    exact (mul_le_mul_of_nonneg_left hx_inf_z (zpow_pos hp_pos _).le).trans_eq
      (by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hp_pos.ne')])
  have hmem_span : ι ⟨x', (mem_unitBallSubring_iff (N r) hr1 hna_r x').mpr hx'_r⟩ ∈
      Ideal.span ({ι (p : Br) ^ k} : Set Binf) := by
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨((u ^ (-(k : ℤ)) : Bˣ) : B) * x',
        (mem_unitBallSubring_iff Ninf ((hle_inf 1).trans hr1) hna_inf _).mpr hw_inf⟩,
        Subtype.ext ?_⟩
    have hpk : ((u ^ (k : ℤ) : Bˣ) : B) = (p : B) ^ k := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change x' = (p : B) ^ k * (((u ^ (-(k : ℤ)) : Bˣ) : B) * x')
    rw [← hpk, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]
  obtain ⟨v_r, hv_r⟩ := Ideal.mem_span_singleton.mp
    (hM k ⟨x', (mem_unitBallSubring_iff (N r) hr1 hna_r x').mpr hx'_r⟩ hmem_span)
  have hval_eq : h ^ (k * M) * x' = (p : B) ^ k * (v_r : B) := by
    simpa [h_r] using congrArg Subtype.val hv_r
  have hx'_eq : x' = ((u ^ (k : ℤ) : Bˣ) : B) * (hInv ^ (k * M) * (v_r : B)) := by
    have hpk : ((u ^ (k : ℤ) : Bˣ) : B) = (p : B) ^ k := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    calc
      x' = (hInv * h) ^ (k * M) * x' := by rw [mul_comm hInv h, hhInv, one_pow, one_mul]
      _ = hInv ^ (k * M) * (h ^ (k * M) * x') := by rw [mul_pow, mul_assoc]
      _ = ((u ^ (k : ℤ) : Bˣ) : B) * (hInv ^ (k * M) * (v_r : B)) := by
          rw [hval_eq, hpk]; ring
  have hx'_s : N s x' ≤ (p : ℝ) ^ (-(δ * (k : ℝ))) := by
    have hs1 : N s 1 ≤ 1 := (hmono s hsr 1).trans hr1
    have hvr_s : N s (v_r : B) ≤ 1 :=
      (hmono s hsr (v_r : B)).trans ((mem_unitBallSubring_iff (N r) hr1 hna_r _).mp v_r.2)
    rw [hx'_eq, ringSeminorm_mul_zpow_pUnit_eq hpInv hfp_s hfpInv_s (k : ℤ)]
    rcases hs_bound with rfl | ⟨hM_ne0, hs_hinv⟩
    · simp only [mul_zero, pow_zero, one_mul]
      calc
        (p : ℝ) ^ (-(k : ℤ)) * N s (v_r : B)
          ≤ (p : ℝ) ^ (-(k : ℝ)) := by
            rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
            exact (mul_le_mul_of_nonneg_left hvr_s (Real.rpow_pos_of_pos hp_pos _).le).trans_eq
              (mul_one _)
        _ ≤ (p : ℝ) ^ (-(δ * (k : ℝ))) := Real.rpow_le_rpow_of_exponent_le hp1.le
            (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne0
      have hpow_le : N s (hInv ^ (k * M)) ≤ (p : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
        calc
          N s (hInv ^ (k * M))
            ≤ (N s hInv) ^ (k * M) := map_pow_le_pow' hs1 hInv (k * M)
          _ ≤ ((p : ℝ) ^ ((1 - δ) / (M : ℝ))) ^ (k * M) :=
              pow_le_pow_left₀ (apply_nonneg (N s) hInv) hs_hinv (k * M)
          _ = (p : ℝ) ^ (((1 - δ) / (M : ℝ)) * ((k * M : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          _ = (p : ℝ) ^ ((1 - δ) * (k : ℝ)) := by congr 1; push_cast; field_simp [hM_ne]
      calc
        (p : ℝ) ^ (-(k : ℤ)) * N s (hInv ^ (k * M) * (v_r : B))
          ≤ (p : ℝ) ^ (-(k : ℤ)) * (N s (hInv ^ (k * M)) * N s (v_r : B)) := by
            gcongr; exact map_mul_le_mul (N s) _ _
        _ ≤ (p : ℝ) ^ (-(k : ℤ)) * ((p : ℝ) ^ ((1 - δ) * (k : ℝ)) * 1) := by gcongr
        _ = (p : ℝ) ^ (-(k : ℝ)) * (p : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
            rw [mul_one, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        _ = (p : ℝ) ^ (-(k : ℝ) + (1 - δ) * (k : ℝ)) := (Real.rpow_add hp_pos _ _).symm
        _ = (p : ℝ) ^ (-(δ * (k : ℝ))) := by congr 1; ring
  have hx_eq : x = ((u ^ (-z) : Bˣ) : B) * x' := by
    simp only [x', ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
  rw [hx_eq, ringSeminorm_mul_zpow_pUnit_eq hpInv hfp_s hfpInv_s (-z) x', neg_neg]
  calc
    (p : ℝ) ^ z * N s x'
      ≤ (p : ℝ) ^ (z : ℝ) * (p : ℝ) ^ (-(δ * (k : ℝ))) := by rw [Real.rpow_intCast]; gcongr
    _ = (p : ℝ) ^ ((z : ℝ) - δ * (k : ℝ)) := by
        rw [← Real.rpow_add hp_pos, sub_eq_add_neg]
    _ ≤ (p : ℝ) ^ (c - δ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)

/-- `Filter.Tendsto` form of `exists_seminorm_le_of_seminorm_infty_le`, where
`Tendsto (fun s ↦ N s hInv) atTop (𝓝 1)`. -/
theorem exists_seminorm_le_of_seminorm_infty_le_of_tendsto {B : Type*} [CommRing B]
    {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (N : ℕ → RingSeminorm B) (Ninf : RingSeminorm B)
    (h hInv pInv : B) (hhInv : h * hInv = 1) (hpInv : (p : B) * pInv = 1)
    (hr1 : N r 1 ≤ 1) (hna_r : IsNonarchimedean (N r)) (hna_inf : IsNonarchimedean Ninf)
    (hmono : ∀ s ≥ r, ∀ x : B, N s x ≤ N r x)
    (hle_inf : ∀ x : B, Ninf x ≤ N r x)
    (hp_r : N r (p : B) ≤ (p : ℝ)⁻¹) (hpInv_r : N r pInv ≤ (p : ℝ))
    (hval_r : ∀ x : B, N r x = 0 ∨ ∃ z : ℤ, N r x = (p : ℝ) ^ z)
    (hval_inf : ∀ x : B, Ninf x = 0 ∨ ∃ z : ℤ, Ninf x = (p : ℝ) ^ z)
    (hh : N r h ≤ 1)
    [IsNoetherianRing
      (unitBallSubring (N r) hr1 hna_r ⧸
        Ideal.span ({(p : unitBallSubring (N r) hr1 hna_r)} : Set _))]
    (hker : ∀ x : unitBallSubring (N r) hr1 hna_r,
      Subring.inclusion (fun y hy ↦
        (mem_unitBallSubring_iff Ninf ((hle_inf 1).trans hr1) hna_inf y).mpr
          ((hle_inf y).trans ((mem_unitBallSubring_iff (N r) hr1 hna_r y).mp hy))) x ∈
        Ideal.span ({(p : unitBallSubring Ninf ((hle_inf 1).trans hr1) hna_inf)} : Set _) →
      ∃ n : ℕ, (⟨h, (mem_unitBallSubring_iff (N r) hr1 hna_r h).mpr hh⟩ :
          unitBallSubring (N r) hr1 hna_r) ^ n * x ∈
        Ideal.span ({(p : unitBallSubring (N r) hr1 hna_r)} : Set _))
    (htend : Tendsto (fun s ↦ N s hInv) atTop (𝓝 1))
    {δ : ℝ} (hδ : δ < 1) :
    ∃ s ≥ r, ∀ (k : ℕ) (x : B) (c : ℝ),
      Ninf x ≤ (p : ℝ) ^ (c - (k : ℝ)) →
      N r x ≤ (p : ℝ) ^ c →
      N s x ≤ (p : ℝ) ^ (c - δ * (k : ℝ)) := by
  refine exists_seminorm_le_of_seminorm_infty_le r N Ninf h hInv pInv hhInv hpInv hr1 hna_r hna_inf
    hmono hle_inf hp_r hpInv_r hval_r hval_inf hh hker (fun ε hε ↦ ?_) hδ
  have h1lt : (1 : ℝ) < (p : ℝ) ^ ε :=
    Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.out.one_lt) hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds h1lt))
  exact ⟨max r s₀, le_max_left r s₀, (hs₀ (max r s₀) (le_max_right r s₀)).le⟩

end BanachHasseInterpolation

section Witnesses

/-- Concrete nontrivial witness for `exists_hasse_pow_mul_mem_pow_span` on the localization
`ℤ_[p][X] → Localization.Away X` with `π = p` and `h = X`. -/
theorem exists_hasse_pow_mul_mem_pow_span_padicInt_poly_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ M : ℕ, ∀ (k : ℕ) (f : Polynomial ℤ_[p]),
      algebraMap (Polynomial ℤ_[p]) (Localization.Away (Polynomial.X : Polynomial ℤ_[p])) f ∈
        Ideal.span (Set.singleton (algebraMap (Polynomial ℤ_[p])
          (Localization.Away (Polynomial.X : Polynomial ℤ_[p])) (p : Polynomial ℤ_[p]) ^ k)) →
      (Polynomial.X : Polynomial ℤ_[p]) ^ (k * M) * f ∈
        Ideal.span (Set.singleton ((p : Polynomial ℤ_[p]) ^ k)) := by
  let R := Polynomial ℤ_[p]
  let S := Localization.Away (Polynomial.X : R)
  let φ : R →+* S := algebraMap R S
  have hker : ∀ f : R, φ f ∈ Ideal.span ({φ (p : R)} : Set S) →
      ∃ n : ℕ, (Polynomial.X : R) ^ n * f ∈ Ideal.span ({(p : R)} : Set R) := fun f hf ↦ by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hf
    obtain ⟨⟨g, ⟨y, m, rfl⟩⟩, hgs⟩ :=
      IsLocalization.surj (Submonoid.powers (Polynomial.X : R)) s
    have hmul : φ ((Polynomial.X : R) ^ m * f) = φ ((p : R) * g) := by
      calc
        φ ((Polynomial.X : R) ^ m * f) = φ ((Polynomial.X : R) ^ m) * φ f := map_mul _ _ _
        _ = φ (p : R) * (s * φ ((Polynomial.X : R) ^ m)) := by rw [hs]; ring
        _ = φ (p : R) * φ g := by rw [hgs]
        _ = φ ((p : R) * g) := (map_mul _ _ _).symm
    exact ⟨m, Ideal.mem_span_singleton.mpr ⟨g, IsLocalization.injective S
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)) hmul⟩⟩
  have hreg : ∀ y : S, φ (p : R) * y = 0 → y = 0 := fun y hy ↦ by
    have hp_ne : φ (p : R) ≠ 0 := fun h0 ↦ by
      have hp0 : (p : R) = 0 := IsLocalization.injective S
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
        (by simpa [φ] using h0)
      have h0' : (p : ℤ_[p]) = 0 := Polynomial.C_eq_zero.mp (by simpa using hp0)
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero h0'
    exact (mul_eq_zero.mp hy).resolve_left hp_ne
  exact exists_hasse_pow_mul_mem_pow_span φ (p : R) Polynomial.X hker hreg

/-- Concrete positive and negative membership witnesses for `unitBallSubring` on `ℚ_[p]`. -/
theorem unitBallSubring_padic_witness (p : ℕ) [hp : Fact p.Prime] :
    let h1 : normRingSeminorm ℚ_[p] 1 ≤ 1 := by change ‖(1 : ℚ_[p])‖ ≤ 1; simp
    let hna : IsNonarchimedean (normRingSeminorm ℚ_[p]) :=
      IsUltrametricDist.isNonarchimedean_norm (R := ℚ_[p])
    (1 : ℚ_[p]) ∈ unitBallSubring (normRingSeminorm ℚ_[p]) h1 hna ∧
      ((p : ℚ_[p])⁻¹) ∉ unitBallSubring (normRingSeminorm ℚ_[p]) h1 hna := by
  intro h1 hna
  constructor
  · rw [mem_unitBallSubring_iff]; exact h1
  · rw [mem_unitBallSubring_iff]
    change ¬ ‖(p : ℚ_[p])⁻¹‖ ≤ 1
    rw [norm_inv, Padic.norm_p, inv_inv, not_le]
    exact Nat.one_lt_cast.mpr hp.out.one_lt

end Witnesses

end Padic
