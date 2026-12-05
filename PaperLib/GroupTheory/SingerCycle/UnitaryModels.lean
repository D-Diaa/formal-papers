module

public import PaperLib.GroupTheory.SingerCycle.UnitaryHermitian

import PaperLib.FieldTheory.Galois.SemilinearGroup.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Odd- and Even-Degree Unitary Singer Cycle Models

Explicit Hermitian space models of odd-degree (`n = [L : E]` odd, Hermitian form
`Tr_{L/E}(u · v^{q^n})`) and even-degree (`2m = 2 [L : E]`, hyperbolic Hermitian form on
`L × ConjSpace E L`) unitary Singer cycles and their semidirect Frobenius normalizers over finite
fields equipped with a quadratic involution (`FiniteField.IsQuadraticInvolution (starRingEnd E)`).

## Main declarations

- `SingerCycle.oddUnitarySingerUnit`, `SingerCycle.oddUnitaryForm`,
  `SingerCycle.oddUnitarySingerHom`, `SingerCycle.oddUnitarySinger`, `SingerCycle.oddUnitaryFrob`,
  `SingerCycle.oddUnitarySingerNormalizer`, `SingerCycle.oddUnitarySingerNormalizer_prime_order`,
  `SingerCycle.oddUnitarySingerNormalizer_finrank_fixed_eq_zero_or_div`,
  `SingerCycle.oddUnitarySinger_natCard_isConj_inter_le`
- `SingerCycle.ConjSpace`, `SingerCycle.evenUnitaryForm`, `SingerCycle.evenUnitarySingerHom`,
  `SingerCycle.evenUnitarySinger`, `SingerCycle.evenUnitaryFrob`,
  `SingerCycle.evenUnitarySingerNormalizer`, `SingerCycle.evenUnitarySingerNormalizer_prime_order`,
  `SingerCycle.evenUnitarySingerNormalizer_finrank_fixed_eq_zero_or_div`,
  `SingerCycle.evenUnitarySinger_natCard_isConj_inter_le`
-/

@[expose] public section
namespace SingerCycle

private lemma ringEquiv_mul_apply {R : Type*} [Ring R] (e₁ e₂ : R ≃+* R) (x : R) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

private lemma fin_eq_of_pow_eq {G : Type*} [Group G] {φ : G} {n : ℕ} (hord : orderOf φ = n)
    {i j : Fin n} (heq : φ ^ i.1 = φ ^ j.1) : i = j := Fin.ext <| by
  have hdvd : (orderOf φ : ℤ) ∣ (i.1 : ℤ) - j.1 := orderOf_dvd_iff_zpow_eq_one.mpr <| by
    rw [zpow_sub, zpow_natCast, zpow_natCast, heq, mul_inv_cancel]
  rw [hord] at hdvd; obtain ⟨m, hm⟩ := hdvd; have : m = 0 := by nlinarith [i.2, j.2]
  subst this; omega

/-! ### 1. Odd-Degree Unitary Singer Model -/
section OddUnitaryModel
section OddUnitBasic
variable (E L : Type*) [Field E] [StarRing E] [Field L] [Algebra E L]
/-- The norm-one unit subgroup `{a : Lˣ | a ^ (q^n + 1) = 1}` for odd `n = [L : E]`. -/
def oddUnitarySingerUnit : Subgroup Lˣ where
  carrier := {a | (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
    Module.finrank E L + 1) = 1}
  one_mem' := one_pow _
  mul_mem' {a b} ha hb := by
    change ((a * b : Lˣ) : L) ^ _ = 1; change (a : L) ^ _ = 1 at ha; change (b : L) ^ _ = 1 at hb
    rw [Units.val_mul, mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change ((a⁻¹ : Lˣ) : L) ^ _ = 1; change (a : L) ^ _ = 1 at ha
    rw [Units.val_inv_eq_inv_val, inv_pow, ha, inv_one]

@[simp, grind =]
theorem mem_oddUnitarySingerUnit_iff {a : Lˣ} :
    a ∈ oddUnitarySingerUnit E L ↔
      (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
        Module.finrank E L + 1) = 1 := Iff.rfl
end OddUnitBasic

variable (E L : Type*) [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]
private lemma odd_qFrob_algebraMap (hn : Odd (Module.finrank E L)) (c : E) :
    (qFrobEquiv E L ^ Module.finrank E L) (algebraMap E L c) = algebraMap E L (star c) := by
  obtain ⟨k, hk⟩ := hn; rw [hk]; clear hk
  induction k with
  | zero => simpa using qFrobEquiv_algebraMap E L c
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ringEquiv_mul_apply, ih, sq,
      ringEquiv_mul_apply, qFrobEquiv_algebraMap, qFrobEquiv_algebraMap, star_star]

private lemma odd_qFrob_involutive (x : L) :
    (qFrobEquiv E L ^ Module.finrank E L) ((qFrobEquiv E L ^ Module.finrank E L) x) = x := by
  rw [← ringEquiv_mul_apply, ← pow_add, ← two_mul, qFrobEquiv_pow_apply, ← natCard_L_eq E L]
  let _ := Fintype.ofFinite L; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

private lemma odd_trace_qFrob (hn : Odd (Module.finrank E L)) (x : L) :
    Algebra.trace E L ((qFrobEquiv E L ^ Module.finrank E L) x) = star (Algebra.trace E L x) := by
  obtain ⟨k, hk⟩ := hn; rw [hk]; clear hk
  induction k generalizing x with
  | zero => simpa using trace_qFrobEquiv E L x
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ringEquiv_mul_apply, sq,
      ringEquiv_mul_apply, trace_qFrobEquiv, trace_qFrobEquiv, star_star, ih]

/-- The nondegenerate Hermitian form `Φ(u, v) = Tr_{L/E}(u · v^{q^n})` for odd `n = [L : E]`. -/
noncomputable def oddUnitaryForm (hn : Odd (Module.finrank E L)) :
    L →ₗ[E] L →ₛₗ[starRingEnd E] E where
  toFun u :=
    { toFun := fun v ↦ Algebra.trace E L (u * (qFrobEquiv E L ^ Module.finrank E L) v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, mul_add, map_add]
      map_smul' := fun c v ↦ by
        rw [Algebra.smul_def, map_mul (qFrobEquiv E L ^ Module.finrank E L),
          odd_qFrob_algebraMap E L hn c, ← mul_assoc, mul_comm u, mul_assoc, ← Algebra.smul_def,
          map_smul, starRingEnd_apply, smul_eq_mul] }
  map_add' _ _ := by ext v; simp [add_mul]
  map_smul' _ _ := by ext v; simp

@[simp, grind =]
theorem oddUnitaryForm_apply (hn : Odd (Module.finrank E L)) (u v : L) :
    oddUnitaryForm E L hn u v =
      Algebra.trace E L (u * v ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
        Module.finrank E L)) := by
  simp only [oddUnitaryForm, LinearMap.coe_mk, AddHom.coe_mk, qFrobEquiv_pow_apply]

/-- `oddUnitaryForm E L hn` is Hermitian-symmetric. -/
theorem oddUnitaryForm_isSymm (hn : Odd (Module.finrank E L)) :
    (oddUnitaryForm E L hn).flip.IsSymm := ⟨fun u v ↦ by
  simp only [LinearMap.flip_apply, starRingEnd_apply, oddUnitaryForm_apply,
    ← qFrobEquiv_pow_apply E L]
  rw [← odd_trace_qFrob E L hn, map_mul, odd_qFrob_involutive E L u, mul_comm]⟩

/-- `oddUnitaryForm E L hn` is left-separating. -/
theorem oddUnitaryForm_separatingLeft (hn : Odd (Module.finrank E L)) :
    (oddUnitaryForm E L hn).SeparatingLeft := fun u hu ↦ by
  by_contra hu0
  obtain ⟨w, hw⟩ := FiniteField.trace_surjective (K := E) (L := L) (1 : E)
  have hv := hu ((qFrobEquiv E L ^ Module.finrank E L) (u⁻¹ * w))
  rw [oddUnitaryForm_apply, ← qFrobEquiv_pow_apply E L, odd_qFrob_involutive E L,
    mul_inv_cancel_left₀ hu0, hw] at hv
  exact one_ne_zero hv

/-- `oddUnitaryForm E L hn` is nondegenerate. -/
theorem oddUnitaryForm_nondegenerate (hn : Odd (Module.finrank E L)) :
    (oddUnitaryForm E L hn).Nondegenerate :=
  ⟨oddUnitaryForm_separatingLeft E L hn, fun v hv ↦ oddUnitaryForm_separatingLeft E L hn v
    fun u ↦ (oddUnitaryForm_isSymm E L hn).eq_iff.mp (hv u)⟩

/-- `oddUnitarySingerUnit E L` has cardinality `q ^ [L : E] + 1`, where `q = |Fix(star)|`. -/
theorem natCard_oddUnitarySingerUnit :
    Nat.card (oddUnitarySingerUnit E L) =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L + 1 := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)); set n := Module.finrank E L
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hqn_gt : 1 < q ^ n := one_lt_pow₀ hq (Module.finrank_pos (R := E) (M := L)).ne'
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf θ = q ^ (2 * n) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_units, natCard_L_eq E L]
  have hfac : q ^ (2 * n) - 1 = (q ^ n + 1) * (q ^ n - 1) := by
    zify [show 1 ≤ q ^ n by omega, show 1 ≤ q ^ (2 * n) by exact Nat.one_le_pow _ _ (by omega)]
    rw [show (q : ℤ) ^ (2 * n) = ((q : ℤ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]; ring
  let η : oddUnitarySingerUnit E L := ⟨θ ^ (q ^ n - 1), by
    rw [mem_oddUnitarySingerUnit_iff]
    have h1 : (θ ^ (q ^ n - 1)) ^ (q ^ n + 1) = 1 := by
      rw [← pow_mul, mul_comm, ← hfac, ← hord, pow_orderOf_eq_one]
    simpa [q, n] using congrArg Units.val h1⟩
  have hgen : ∀ a : oddUnitarySingerUnit E L, a ∈ Subgroup.zpowers η := fun a ↦ by
    obtain ⟨k, hk⟩ := hθ a.1; dsimp only at hk
    have hpow : (θ ^ k) ^ (q ^ n + 1) = 1 := by
      rw [hk]; exact Units.ext (by simpa [q, n] using (mem_oddUnitarySingerUnit_iff E L).mp a.2)
    rw [← zpow_natCast, ← zpow_mul] at hpow
    have hdvd : ((q ^ (2 * n) - 1 : ℕ) : ℤ) ∣ k * (q ^ n + 1 : ℕ) :=
      hord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hpow
    rw [hfac, Nat.cast_mul, mul_comm ((q ^ n + 1 : ℕ) : ℤ),
      mul_dvd_mul_iff_right (by positivity : ((q ^ n + 1 : ℕ) : ℤ) ≠ 0)] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m, Subtype.ext (by
      change (θ ^ (q ^ n - 1)) ^ m = a.1
      rw [← zpow_natCast, ← zpow_mul, ← hm, hk])⟩
  rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, Subgroup.orderOf_mk]
  change orderOf (θ ^ (q ^ n - 1)) = q ^ n + 1
  rw [orderOf_pow, hord, hfac, Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (by omega)]

/-- Embedding of `oddUnitarySingerUnit` into `hermitianUnitarySubgroup (oddUnitaryForm)`. -/
noncomputable def oddUnitarySingerHom (hn : Odd (Module.finrank E L)) :
    oddUnitarySingerUnit E L →* hermitianUnitarySubgroup (oddUnitaryForm E L hn) where
  toFun a :=
    ⟨{ toFun := fun v ↦ (a.1 : L) * v, invFun := fun v ↦ ((a.1⁻¹ : Lˣ) : L) * v
       left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
       map_add' := fun _ _ ↦ mul_add _ _ _
       map_smul' := fun _ _ ↦ by simp [Algebra.smul_def, mul_left_comm] },
      fun u v ↦ by
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, oddUnitaryForm_apply,
          mul_pow]
        set qn := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L
        have ha : (a.1 : L) * (a.1 : L) ^ qn = 1 := by
          rw [← pow_succ']; exact (mem_oddUnitarySingerUnit_iff E L).mp a.2
        rw [show (a.1 : L) * u * ((a.1 : L) ^ qn * v ^ qn) =
            ((a.1 : L) * (a.1 : L) ^ qn) * (u * v ^ qn) by ring, ha, one_mul]⟩
  map_one' := by ext v; simp
  map_mul' _ _ := by ext v; simp [mul_assoc]

@[simp, grind =]
theorem oddUnitarySingerHom_apply (hn : Odd (Module.finrank E L))
    (a : oddUnitarySingerUnit E L) (v : L) :
    (oddUnitarySingerHom E L hn a).1 v = (a.1 : L) * v := rfl

/-- `oddUnitarySingerHom E L hn` is injective. -/
theorem oddUnitarySingerHom_injective (hn : Odd (Module.finrank E L)) :
    Function.Injective (oddUnitarySingerHom E L hn) := fun _ _ h ↦
  Subtype.ext (Units.ext (by simpa using DFunLike.congr_fun (congrArg Subtype.val h) 1))

/-- The odd-degree unitary Singer cycle `Sin_n^-(q)`. -/
noncomputable def oddUnitarySinger (hn : Odd (Module.finrank E L)) :
    Subgroup (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) :=
  (oddUnitarySingerHom E L hn).range

lemma oddUnitarySinger_def (hn : Odd (Module.finrank E L)) :
    oddUnitarySinger E L hn = (oddUnitarySingerHom E L hn).range := rfl

@[simp, grind =]
theorem mem_oddUnitarySinger_iff {hn : Odd (Module.finrank E L)}
    {g : hermitianUnitarySubgroup (oddUnitaryForm E L hn)} :
    g ∈ oddUnitarySinger E L hn ↔
      ∃ a : oddUnitarySingerUnit E L, oddUnitarySingerHom E L hn a = g := Iff.rfl

/-- `oddUnitarySinger E L hn` has cardinality `q ^ [L : E] + 1`, where `q = |Fix(star)|`. -/
theorem natCard_oddUnitarySinger (hn : Odd (Module.finrank E L)) :
    Nat.card (oddUnitarySinger E L hn) =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L + 1 := by
  rw [oddUnitarySinger_def, MonoidHom.range_eq_map,
    Subgroup.card_map_of_injective (oddUnitarySingerHom_injective E L hn), Subgroup.card_top,
    natCard_oddUnitarySingerUnit]

/-- The scalar unitary subgroup is contained in the odd-degree unitary Singer cycle. -/
theorem hermitianScalarSubgroup_le_oddUnitarySinger (hn : Odd (Module.finrank E L)) :
    hermitianScalarSubgroup (oddUnitaryForm E L hn) ≤ oddUnitarySinger E L hn := by
  intro _ hg
  obtain ⟨u, rfl⟩ := mem_hermitianScalarSubgroup_iff.mp hg
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hu_pow : (u : E) ^ (q + 1) = 1 := by
    rw [pow_succ', ← FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
      (σ := starRingEnd E), starRingEnd_apply]; exact u.2.2
  have hu_pow_n : (u : E) ^ (q ^ Module.finrank E L + 1) = 1 := by
    obtain ⟨m, hm⟩ := by simpa using hn.nat_add_dvd_pow_add_pow q 1
    rw [hm, pow_mul, hu_pow, one_pow]
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by
    have := u.2.2; rw [h0, zero_mul] at this; exact zero_ne_one this
  let au : Lˣ := Units.mk0 (algebraMap E L (u : E))
    ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hu_ne)
  refine ⟨⟨au, by
    rw [mem_oddUnitarySingerUnit_iff]; change (algebraMap E L (u : E)) ^ (q ^ _ + 1) = 1
    rw [← map_pow, hu_pow_n, map_one]⟩, ?_⟩
  ext v; simp [au, Algebra.smul_def]

/-- The Frobenius automorphism `v ↦ v ^ (q^2)` inside `hermitianUnitarySubgroup`. -/
noncomputable def oddUnitaryFrob (hn : Odd (Module.finrank E L)) :
    hermitianUnitarySubgroup (oddUnitaryForm E L hn) :=
  ⟨(qSqFrobAlgEquiv E L).toLinearEquiv, fun u v ↦ by
    rw [oddUnitaryForm_apply, oddUnitaryForm_apply, AlgEquiv.toLinearEquiv_apply,
      AlgEquiv.toLinearEquiv_apply, qSqFrobAlgEquiv_apply, qSqFrobAlgEquiv_apply, ← pow_mul,
      mul_comm (Nat.card _ ^ 2), pow_mul, ← mul_pow, ← qFrobEquiv_pow_apply E L 2, pow_two,
      ringEquiv_mul_apply, trace_qFrobEquiv, trace_qFrobEquiv, star_star]⟩

@[simp, grind =]
theorem oddUnitaryFrob_apply (hn : Odd (Module.finrank E L)) (v : L) :
    (oddUnitaryFrob E L hn).1 v =
      v ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ 2) :=
  qSqFrobAlgEquiv_apply E L v

theorem oddUnitaryFrob_pow_apply (hn : Odd (Module.finrank E L)) (k : ℕ) (v : L) :
    ((oddUnitaryFrob E L hn).1 ^ k) v =
      v ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, oddUnitaryFrob_apply, ih, ← pow_mul, ← pow_add,
      show 2 * k + 2 = 2 * (k + 1) by ring]

/-- The Frobenius element `oddUnitaryFrob E L hn` has order `[L : E]`. -/
theorem orderOf_oddUnitaryFrob (hn : Odd (Module.finrank E L)) :
    orderOf (oddUnitaryFrob E L hn) = Module.finrank E L := by
  rw [← orderOf_qSqFrobAlgEquiv E L]
  refine orderOf_eq_orderOf_iff.mpr fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v
  · simpa [oddUnitaryFrob_pow_apply, qSqFrobAlgEquiv_pow_apply] using
      DFunLike.congr_fun (congrArg Subtype.val h) v
  · simpa [oddUnitaryFrob_pow_apply, qSqFrobAlgEquiv_pow_apply] using DFunLike.congr_fun h v

/-- Conjugating `oddUnitarySingerHom E L hn a` by `oddUnitaryFrob E L hn` raises `a` to `q ^ 2`. -/
theorem oddUnitaryFrob_conj_singer (hn : Odd (Module.finrank E L))
    (a : oddUnitarySingerUnit E L) :
    oddUnitaryFrob E L hn * oddUnitarySingerHom E L hn a * (oddUnitaryFrob E L hn)⁻¹ =
      oddUnitarySingerHom E L hn
        (a ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ 2)) := by
  apply mul_inv_eq_of_eq_mul; ext v
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, oddUnitaryFrob_apply, oddUnitarySingerHom_apply,
    mul_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val]

private lemma oddUnitaryFrob_pow_mul_singer (hn : Odd (Module.finrank E L)) (s : ℕ)
    (a : oddUnitarySingerUnit E L) :
    oddUnitaryFrob E L hn ^ s * oddUnitarySingerHom E L hn a =
      oddUnitarySingerHom E L hn
        (a ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * s))) *
        oddUnitaryFrob E L hn ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc,
      eq_mul_of_mul_inv_eq (oddUnitaryFrob_conj_singer E L hn _), mul_assoc, ← pow_succ',
      ← pow_mul, ← pow_add, show 2 * s + 2 = 2 * (s + 1) by ring]

/-- The odd-degree unitary Singer normalizer `Sin_n^-(q) ⋊ ⟨φ⟩`. -/
noncomputable def oddUnitarySingerNormalizer (hn : Odd (Module.finrank E L)) :
    Subgroup (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) :=
  oddUnitarySinger E L hn ⊔ Subgroup.zpowers (oddUnitaryFrob E L hn)

lemma oddUnitarySingerNormalizer_def (hn : Odd (Module.finrank E L)) :
    oddUnitarySingerNormalizer E L hn =
      oddUnitarySinger E L hn ⊔ Subgroup.zpowers (oddUnitaryFrob E L hn) := rfl

/-- Unique semidirect representation in `oddUnitarySingerNormalizer E L hn`. -/
theorem oddUnitarySingerNormalizer_existsUnique_rep (hn : Odd (Module.finrank E L))
    {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hh : h ∈ oddUnitarySingerNormalizer E L hn) :
    ∃! p : oddUnitarySingerUnit E L × Fin (Module.finrank E L),
      oddUnitarySingerHom E L hn p.1 * oddUnitaryFrob E L hn ^ p.2.1 = h := by
  obtain ⟨p, hp⟩ := semidirect_exists_rep (oddUnitarySingerHom E L hn) (oddUnitaryFrob E L hn)
    Module.finrank_pos (orderOf_oddUnitaryFrob E L hn)
    (fun a ↦ ⟨_, eq_mul_of_mul_inv_eq (oddUnitaryFrob_conj_singer E L hn a)⟩) hh
  refine ⟨p, hp, fun p' hp' ↦ ?_⟩
  have heq := hp'.trans hp.symm
  have h1 := DFunLike.congr_fun (congrArg Subtype.val heq) 1
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, oddUnitarySingerHom_apply, Subgroup.coe_pow,
    oddUnitaryFrob_pow_apply, one_pow, mul_one] at h1
  have ha : p'.1 = p.1 := Subtype.ext (Units.ext h1)
  exact Prod.ext ha (fin_eq_of_pow_eq (orderOf_oddUnitaryFrob E L hn) (mul_left_cancel (ha ▸ heq)))

/-- The cardinality of `oddUnitarySingerNormalizer E L hn` is `[L : E] * (q ^ [L : E] + 1)`. -/
theorem natCard_oddUnitarySingerNormalizer (hn : Odd (Module.finrank E L)) :
    Nat.card (oddUnitarySingerNormalizer E L hn) =
      Module.finrank E L *
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L + 1) := by
  rw [semidirect_card (oddUnitarySingerHom E L hn) (oddUnitaryFrob E L hn)
    (oddUnitarySingerNormalizer_def E L hn)
    (fun _ hh ↦ oddUnitarySingerNormalizer_existsUnique_rep E L hn hh),
    natCard_oddUnitarySingerUnit]

/-- Prime-order normal form in `oddUnitarySingerNormalizer E L hn`: for prime `r ∣ [L : E]`,
the exponent `t` is divisible by `(-q) ^ ([L : E] / r) - 1`. -/
theorem oddUnitarySingerNormalizer_prime_order (hn : Odd (Module.finrank E L))
    {η : oddUnitarySingerUnit E L}
    (hη : ∀ x : oddUnitarySingerUnit E L, x ∈ Subgroup.zpowers η)
    {t : ℤ} {j r : ℕ} (hj : j < Module.finrank E L) (hr : r.Prime) (hrn : r ∣ Module.finrank E L)
    (hord : orderOf (oddUnitarySingerHom E L hn (η ^ t) * oddUnitaryFrob E L hn ^ j) = r) :
    ∃ j₁ : ℤ, t = j₁ *
      ((-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ)) ^
        (Module.finrank E L / r) - 1) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hpow_form : ∀ (m : ℕ) (a : oddUnitarySingerUnit E L),
      (oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ j) ^ m =
        oddUnitarySingerHom E L hn (a ^ (∑ k ∈ Finset.range m, q ^ (2 * j * k))) *
          oddUnitaryFrob E L hn ^ (j * m) := fun m a ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, mul_assoc, ← mul_assoc (oddUnitaryFrob E L hn ^ (j * m)),
        oddUnitaryFrob_pow_mul_singer E L hn (j * m) a, ← mul_assoc, ← mul_assoc, ← map_mul,
        ← pow_add, Finset.sum_range_succ, show 2 * (j * m) = 2 * j * m by ring, mul_assoc,
        ← pow_add, ← Nat.mul_succ]
  have hpow_r := hord ▸ pow_orderOf_eq_one
    (oddUnitarySingerHom E L hn (η ^ t) * oddUnitaryFrob E L hn ^ j)
  rw [hpow_form] at hpow_r
  have h1 := DFunLike.congr_fun (congrArg Subtype.val hpow_r) 1
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, oddUnitarySingerHom_apply, Subgroup.coe_pow,
    oddUnitaryFrob_pow_apply, one_pow, mul_one, Subgroup.coe_one] at h1
  have ha1 : (η ^ t) ^ (∑ k ∈ Finset.range r, q ^ (2 * j * k)) = 1 := Subtype.ext (Units.ext h1)
  have hnjr : Module.finrank E L ∣ j * r := orderOf_oddUnitaryFrob E L hn ▸
    orderOf_dvd_iff_pow_eq_one.mpr (by rwa [ha1, map_one, one_mul] at hpow_r)
  have ha_pow : (η ^ t) ^ (∑ k ∈ Finset.range r, (-(q : ℤ)) ^ (2 * j * k)) = 1 := by
    have hs : (∑ k ∈ Finset.range r, (-(q : ℤ)) ^ (2 * j * k)) =
        ((∑ k ∈ Finset.range r, q ^ (2 * j * k) : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * j * k = 2 * (j * k) by ring, pow_mul, neg_sq, ← pow_mul]
    rw [hs, zpow_natCast]; exact ha1
  have hη_ord : orderOf η = ((-(q : ℤ)) ^ Module.finrank E L - 1).natAbs := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hη, natCard_oddUnitarySingerUnit, hn.neg_pow,
      show -(q : ℤ) ^ Module.finrank E L - 1 = -((q ^ Module.finrank E L + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  have hΦ : ∑ k ∈ Finset.range r, ((-(q : ℤ)) ^ (Module.finrank E L / r)) ^ k ≠ 0 := fun h0 ↦ by
    have hm := geom_sum_mul ((-(q : ℤ)) ^ (Module.finrank E L / r)) r
    rw [h0, zero_mul, ← pow_mul, Nat.div_mul_cancel hrn, hn.neg_pow] at hm
    have := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
    have : (0 : ℤ) < (q : ℤ) ^ Module.finrank E L := by positivity
    linarith
  have hcop2 : Nat.Coprime 2 r := by
    rcases hn.of_dvd_nat hrn with ⟨u, hu⟩; rw [Nat.coprime_two_left]; exact ⟨u, hu⟩
  exact prime_order_exponent_dvd hr hrn hj hnjr hcop2 hΦ hη_ord ha_pow

/-- Fixed-point dimension dichotomy in `oddUnitarySingerNormalizer E L hn`: a prime-order element
of order `r` has fixed-point `E`-dimension `0` or `[L : E] / r`. -/
theorem oddUnitarySingerNormalizer_finrank_fixed_eq_zero_or_div (hn : Odd (Module.finrank E L))
    {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hh : h ∈ oddUnitarySingerNormalizer E L hn) {r : ℕ} (hr : r.Prime) (hord : orderOf h = r) :
    Module.finrank E (LinearMap.ker (h.1.toLinearMap - LinearMap.id)) = 0 ∨
      (r ∣ Module.finrank E L ∧
        Module.finrank E (LinearMap.ker (h.1.toLinearMap - LinearMap.id)) =
          Module.finrank E L / r) := by
  obtain ⟨⟨a, j⟩, rfl, _⟩ := oddUnitarySingerNormalizer_existsUnique_rep E L hn hh
  let σ : Gal(L/E) := qSqFrobAlgEquiv E L ^ j.1
  have hker : LinearMap.ker ((oddUnitarySingerHom E L hn a *
      oddUnitaryFrob E L hn ^ j.1).1.toLinearMap - LinearMap.id) =
      PaperLib.SemilinearGroup.fixedSubmodule E a.1 σ := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      LinearEquiv.coe_toLinearMap, Subgroup.coe_mul, mul_apply_eq_comp, oddUnitarySingerHom_apply,
      Subgroup.coe_pow, oddUnitaryFrob_pow_apply, PaperLib.SemilinearGroup.mem_fixedSubmodule_iff,
      σ, qSqFrobAlgEquiv_pow_apply]
  rw [hker]
  have hord_add : orderOf (PaperLib.SemilinearGroup.semilinearAddAut a.1 σ.toRingEquiv) = r := by
    rw [← hord]; refine orderOf_eq_orderOf_iff.mpr fun m ↦ ?_
    have hpow_fn (k : ℕ) (v : L) :
        (PaperLib.SemilinearGroup.semilinearAddAut a.1 σ.toRingEquiv ^ k) v =
        ((oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ j.1) ^ k).1 v := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, Subgroup.coe_mul, mul_apply_eq_comp, ih]
        simp only [PaperLib.SemilinearGroup.semilinearAddAut_apply, AlgEquiv.coe_toRingEquiv, σ,
          qSqFrobAlgEquiv_pow_apply, Subgroup.coe_mul, mul_apply_eq_comp,
          oddUnitarySingerHom_apply, Subgroup.coe_pow, oddUnitaryFrob_pow_apply]
    exact ⟨fun hm ↦ Subtype.ext (LinearEquiv.ext fun v ↦ by rw [← hpow_fn, hm]; rfl),
      fun hm ↦ LinearEquiv.ext fun v ↦ by rw [hpow_fn, hm]; rfl⟩
  exact PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_zero_or_div E hr hord_add

/-- Coprime-order conjugacy bound: `y ∈ oddUnitarySinger E L hn` of prime order `r ∤ [L : E]`
has at most `[L : E]` conjugates in `oddUnitarySingerNormalizer E L hn`. -/
theorem oddUnitarySinger_natCard_isConj_inter_le (hn : Odd (Module.finrank E L))
    {y : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hy : y ∈ oddUnitarySinger E L hn) {r : ℕ} (hr : r.Prime)
    (hrn : ¬ r ∣ Module.finrank E L) (hord : orderOf y = r) :
    Nat.card {x : hermitianUnitarySubgroup (oddUnitaryForm E L hn) |
      x ∈ (oddUnitarySingerNormalizer E L hn :
        Set (hermitianUnitarySubgroup (oddUnitaryForm E L hn))) ∧ IsConj y x} ≤
      Module.finrank E L := by
  have : NeZero (Module.finrank E L) := ⟨(Module.finrank_pos (R := E) (M := L)).ne'⟩
  refine semidirect_natCard_isConj_inter_le (oddUnitarySingerHom E L hn) (oddUnitaryFrob E L hn)
    (oddUnitarySingerNormalizer_def E L hn) (orderOf_oddUnitaryFrob E L hn) hr hrn
    (fun s a ↦ ⟨_, oddUnitaryFrob_pow_mul_singer E L hn s a⟩)
    (fun _ hh ↦ oddUnitarySingerNormalizer_existsUnique_rep E L hn hh) hy hord ?_
  rintro _ ⟨b, rfl⟩ hconj; obtain ⟨a, rfl⟩ := hy; obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have hconj_end :
      g.1.conjAlgEquiv E (Algebra.lmul E L (a.1 : L)) = Algebra.lmul E L (b.1 : L) := by
    ext v
    simpa [LinearEquiv.conjAlgEquiv_apply] using DFunLike.congr_fun (congrArg Subtype.val hg) v
  have hmin_b : Polynomial.aeval (b.1 : L) (minpoly E (a.1 : L)) = 0 := by
    have h0 : Polynomial.aeval (Algebra.lmul E L (b.1 : L)) (minpoly E (a.1 : L)) = 0 := by
      rw [← hconj_end, Polynomial.aeval_algHom_apply (g.1.conjAlgEquiv E),
        Polynomial.aeval_algHom_apply (Algebra.lmul E L), minpoly.aeval, map_zero, map_zero]
    rw [Polynomial.aeval_algHom_apply (Algebra.lmul E L)] at h0
    simpa using LinearMap.congr_fun h0 1
  obtain ⟨k, _, hba⟩ := eq_pow_of_minpoly_root hmin_b
  refine ⟨oddUnitaryFrob E L hn ^ k, Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ _), ?_⟩
  rw [mul_inv_eq_of_eq_mul (oddUnitaryFrob_pow_mul_singer E L hn k a)]
  congr 1; exact Subtype.ext (Units.ext (by simpa using hba.symm))

end OddUnitaryModel

/-! ### 2. Even-Degree Unitary Singer Model -/

section EvenUnitaryModel

/-- Type synonym of `L` carrying the star-twisted `E`-module action `c • v := (star c) •_L v`. -/
def ConjSpace (_E L : Type*) := L

namespace ConjSpace
variable {E L : Type*}

/-- Additive commutative monoid structure transported from `L`. -/
instance [AddCommMonoid L] : AddCommMonoid (ConjSpace E L) := inferInstanceAs (AddCommMonoid L)

/-- Additive commutative group structure transported from `L`. -/
instance [AddCommGroup L] : AddCommGroup (ConjSpace E L) := inferInstanceAs (AddCommGroup L)

/-- Finiteness transported from `L`. -/
instance [Finite L] : Finite (ConjSpace E L) := inferInstanceAs (Finite L)

/-- The canonical additive equivalence `L ≃+ ConjSpace E L`. -/
def toConj (E L : Type*) [AddCommMonoid L] : L ≃+ ConjSpace E L := AddEquiv.refl L

/-- Star-twisted scalar multiplication `c • v := toConj ((star c) • toConj.symm v)`. -/
instance [Star E] [AddCommMonoid L] [SMul E L] : SMul E (ConjSpace E L) :=
  ⟨fun c v ↦ toConj E L ((star c) • (toConj E L).symm v)⟩

@[simp, grind =]
theorem symm_toConj_smul [Star E] [AddCommMonoid L] [SMul E L] (c : E) (x : ConjSpace E L) :
    (toConj E L).symm (c • x) = star c • (toConj E L).symm x := rfl

@[simp, grind =]
theorem toConj_smul [InvolutiveStar E] [AddCommMonoid L] [SMul E L] (c : E) (x : L) :
    toConj E L (c • x) = star c • toConj E L x :=
  (toConj E L).symm.injective (by simp [star_star])

/-- Star-twisted `E`-module structure on `ConjSpace E L`. -/
instance [CommSemiring E] [StarRing E] [AddCommMonoid L] [Module E L] :
    Module E (ConjSpace E L) where
  one_smul v := (toConj E L).symm.injective (by simp)
  mul_smul c₁ c₂ v := (toConj E L).symm.injective (by simp [star_mul, mul_comm, mul_smul])
  smul_zero c := (toConj E L).symm.injective (by simp)
  smul_add c x y := (toConj E L).symm.injective (by simp [smul_add])
  add_smul c₁ c₂ v := (toConj E L).symm.injective (by simp [star_add, add_smul])
  zero_smul v := (toConj E L).symm.injective (by simp)

/-- Any `E`-basis of `L` yields an `E`-basis of `ConjSpace E L`. -/
noncomputable def basisOfBasis {ι : Type*} [Fintype ι] [Field E] [StarRing E]
    [AddCommGroup L] [Module E L] (b : Module.Basis ι E L) :
    Module.Basis ι E (ConjSpace E L) :=
  Module.Basis.mk (v := fun i ↦ toConj E L (b i))
    (linearIndependent_iff'.mpr fun s g h i hi ↦ by
      have h' : ∑ j ∈ s, star (g j) • b j = 0 := by
        simpa [map_sum] using congrArg (toConj E L).symm h
      simpa using congrArg star (linearIndependent_iff'.mp b.linearIndependent s _ h' i hi))
    (fun x _ ↦ by
      have hx : x = ∑ i : ι, star (b.repr ((toConj E L).symm x) i) • toConj E L (b i) := by
        calc x = toConj E L (∑ i : ι, (b.repr ((toConj E L).symm x) i) • b i) :=
              congrArg (toConj E L) (b.sum_repr _).symm
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ toConj_smul _ _
      rw [hx]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem basisOfBasis_apply {ι : Type*} [Fintype ι] [Field E] [StarRing E]
    [AddCommGroup L] [Module E L] (b : Module.Basis ι E L) (i : ι) :
    basisOfBasis b i = toConj E L (b i) := Module.Basis.mk_apply _ _ i

/-- Finite-dimensionality of `ConjSpace E L` inherited from `L`. -/
instance [Field E] [StarRing E] [AddCommGroup L] [Module E L] [FiniteDimensional E L] :
    FiniteDimensional E (ConjSpace E L) :=
  Module.Finite.of_basis (basisOfBasis (Module.finBasis E L))

@[simp]
theorem finrank_eq [Field E] [StarRing E] [AddCommGroup L] [Module E L] [FiniteDimensional E L] :
    Module.finrank E (ConjSpace E L) = Module.finrank E L := by
  rw [Module.finrank_eq_card_basis (basisOfBasis (Module.finBasis E L)), Fintype.card_fin]
end ConjSpace

section EvenFormBasic
variable (E L : Type*) [Field E] [StarRing E] [Field L] [Algebra E L]

/-- Hyperbolic Hermitian form on `L × ConjSpace E L` for even degree `2 * [L : E]`. -/
noncomputable def evenUnitaryForm :
    (L × ConjSpace E L) →ₗ[E] (L × ConjSpace E L) →ₛₗ[starRingEnd E] E where
  toFun u :=
    { toFun := fun v ↦ Algebra.trace E L (u.1 * (ConjSpace.toConj E L).symm v.2) +
        star (Algebra.trace E L (v.1 * (ConjSpace.toConj E L).symm u.2))
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, add_mul, star_add]; ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, ConjSpace.symm_toConj_smul, mul_smul_comm,
          smul_mul_assoc, map_smul, smul_eq_mul, star_mul', starRingEnd_apply]; ring }
  map_add' _ _ := by
    ext v; simp only [Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add, add_mul, mul_add, star_add]; ring
  map_smul' _ _ := by
    ext v; simp only [Prod.smul_fst, Prod.smul_snd, ConjSpace.symm_toConj_smul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
      star_mul', star_star, RingHom.id_apply]; ring

@[simp, grind =]
theorem evenUnitaryForm_apply (u v : L × ConjSpace E L) :
    evenUnitaryForm E L u v = Algebra.trace E L (u.1 * (ConjSpace.toConj E L).symm v.2) +
      star (Algebra.trace E L (v.1 * (ConjSpace.toConj E L).symm u.2)) := rfl

/-- `evenUnitaryForm E L` is Hermitian-symmetric. -/
theorem evenUnitaryForm_isSymm : (evenUnitaryForm E L).flip.IsSymm :=
  ⟨fun u v ↦ by
    simp only [LinearMap.flip_apply, starRingEnd_apply, evenUnitaryForm_apply, star_add, star_star,
      add_comm]⟩

/-- Embedding `Lˣ →* hermitianUnitarySubgroup (evenUnitaryForm E L)` via `(a * u₁, a⁻¹ * u₂)`. -/
noncomputable def evenUnitarySingerHom :
    Lˣ →* hermitianUnitarySubgroup (evenUnitaryForm E L) where
  toFun a :=
    ⟨{ toFun := fun u ↦ ((a : L) * u.1,
         ConjSpace.toConj E L (((a⁻¹ : Lˣ) : L) * (ConjSpace.toConj E L).symm u.2))
       invFun := fun u ↦ (((a⁻¹ : Lˣ) : L) * u.1,
         ConjSpace.toConj E L ((a : L) * (ConjSpace.toConj E L).symm u.2))
       left_inv := fun _ ↦ Prod.ext (by simp) (by simp)
       right_inv := fun _ ↦ Prod.ext (by simp) (by simp)
       map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (by simp [mul_add])
       map_smul' := fun _ _ ↦ Prod.ext (by simp [Algebra.smul_def, mul_left_comm]) (by
         simp only [Prod.smul_snd, RingHom.id_apply, ConjSpace.symm_toConj_smul, mul_smul_comm,
           ConjSpace.toConj_smul, star_star]) },
      fun u v ↦ by
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evenUnitaryForm_apply,
          AddEquiv.symm_apply_apply]
        have hmul (x y : L) : (a : L) * x * (((a⁻¹ : Lˣ) : L) * y) = x * y := by
          rw [show (a : L) * x * (((a⁻¹ : Lˣ) : L) * y) = ((a : L) * ((a⁻¹ : Lˣ) : L)) * (x * y) by
            ring, Units.mul_inv, one_mul]
        rw [hmul, hmul]⟩
  map_one' := by ext u <;> simp
  map_mul' _ _ := by
    ext u
    · simp [mul_assoc]
    · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mul, mul_inv_rev,
        Subgroup.coe_mul, mul_apply_eq_comp, AddEquiv.symm_apply_apply]
      congr 1; ring

@[simp, grind =]
theorem evenUnitarySingerHom_apply (a : Lˣ) (u : L × ConjSpace E L) :
    (evenUnitarySingerHom E L a).1 u =
      ((a : L) * u.1,
        ConjSpace.toConj E L (((a⁻¹ : Lˣ) : L) * (ConjSpace.toConj E L).symm u.2)) := rfl

/-- `evenUnitarySingerHom E L` is injective. -/
theorem evenUnitarySingerHom_injective : Function.Injective (evenUnitarySingerHom E L) :=
  fun _ _ h ↦ Units.ext (by
    simpa using congrArg Prod.fst (DFunLike.congr_fun (congrArg Subtype.val h) (1, 0)))

/-- The even-degree unitary Singer cycle `Sin_{2m}^-(q)`. -/
noncomputable def evenUnitarySinger : Subgroup (hermitianUnitarySubgroup (evenUnitaryForm E L)) :=
  (evenUnitarySingerHom E L).range

lemma evenUnitarySinger_def : evenUnitarySinger E L = (evenUnitarySingerHom E L).range := rfl

@[simp, grind =]
theorem mem_evenUnitarySinger_iff {g : hermitianUnitarySubgroup (evenUnitaryForm E L)} :
    g ∈ evenUnitarySinger E L ↔ ∃ a : Lˣ, evenUnitarySingerHom E L a = g := Iff.rfl

/-- The scalar unitary subgroup is contained in the even-degree unitary Singer cycle. -/
theorem hermitianScalarSubgroup_le_evenUnitarySinger :
    hermitianScalarSubgroup (evenUnitaryForm E L) ≤ evenUnitarySinger E L := by
  intro _ hg
  obtain ⟨u, rfl⟩ := mem_hermitianScalarSubgroup_iff.mp hg
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by
    have := u.2.2; rw [h0, zero_mul] at this; exact zero_ne_one this
  let au : Lˣ := Units.mk0 (algebraMap E L (u : E))
    ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hu_ne)
  have hau_inv : ((au⁻¹ : Lˣ) : L) = algebraMap E L (star (u : E)) :=
    mul_left_cancel₀ au.ne_zero <| by
      rw [Units.mul_inv]; change (1 : L) = algebraMap E L (u : E) * algebraMap E L (star (u : E))
      rw [← map_mul, u.2.2, map_one]
  refine ⟨au, ?_⟩
  ext ⟨u₁, u₂⟩
  · simp [au, Algebra.smul_def]
  · simp [hau_inv, ← Algebra.smul_def, star_star]

/-- `evenUnitaryForm E L` is left-separating for finite `L`. -/
theorem evenUnitaryForm_separatingLeft [Finite L] : (evenUnitaryForm E L).SeparatingLeft :=
    fun u hu ↦ by
  obtain ⟨w, hw⟩ := FiniteField.trace_surjective (K := E) (L := L) (1 : E)
  have hu1 : u.1 = 0 := by
    by_contra h0; have h := hu (0, ConjSpace.toConj E L (u.1⁻¹ * w))
    simp [mul_inv_cancel_left₀ h0, hw] at h
  have hu2 : (ConjSpace.toConj E L).symm u.2 = 0 := by
    by_contra h0; have h := hu (w * ((ConjSpace.toConj E L).symm u.2)⁻¹, 0)
    simp [mul_assoc, inv_mul_cancel₀ h0, hw] at h
  exact Prod.ext hu1 ((ConjSpace.toConj E L).symm.injective (by simpa using hu2))

/-- `evenUnitaryForm E L` is nondegenerate for finite `L`. -/
theorem evenUnitaryForm_nondegenerate [Finite L] : (evenUnitaryForm E L).Nondegenerate :=
  ⟨evenUnitaryForm_separatingLeft E L, fun v hv ↦ evenUnitaryForm_separatingLeft E L v
    fun u ↦ (evenUnitaryForm_isSymm E L).eq_iff.mp (hv u)⟩
end EvenFormBasic

variable (E L : Type*) [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]

/-- `evenUnitarySinger E L` has cardinality `q ^ (2 * [L : E]) - 1`, where `q = |Fix(star)|`. -/
theorem natCard_evenUnitarySinger :
    Nat.card (evenUnitarySinger E L) =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * Module.finrank E L) - 1 := by
  rw [evenUnitarySinger_def, MonoidHom.range_eq_map,
    Subgroup.card_map_of_injective (evenUnitarySingerHom_injective E L), Subgroup.card_top,
    Nat.card_units, natCard_L_eq E L]

/-- The even-degree Frobenius swap `(u₁, u₂) ↦ (u₂^q, u₁^q)`. -/
noncomputable def evenUnitaryFrob : hermitianUnitarySubgroup (evenUnitaryForm E L) :=
  ⟨{ toFun := fun u ↦ (qFrobEquiv E L ((ConjSpace.toConj E L).symm u.2),
       ConjSpace.toConj E L (qFrobEquiv E L u.1))
     invFun := fun u ↦ ((qFrobEquiv E L).symm ((ConjSpace.toConj E L).symm u.2),
       ConjSpace.toConj E L ((qFrobEquiv E L).symm u.1))
     left_inv := fun _ ↦ Prod.ext (by simp) (by simp)
     right_inv := fun _ ↦ Prod.ext (by simp) (by simp)
     map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp)
     map_smul' := fun _ _ ↦ Prod.ext
       (by simp [Algebra.smul_def, qFrobEquiv_algebraMap, star_star])
       ((ConjSpace.toConj E L).symm.injective
         (by simp [Algebra.smul_def, qFrobEquiv_algebraMap])) },
    fun u v ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evenUnitaryForm_apply,
        AddEquiv.symm_apply_apply, ← map_mul, trace_qFrobEquiv, star_star]
      rw [mul_comm v.1, mul_comm u.1, add_comm]⟩

@[simp, grind =]
theorem evenUnitaryFrob_apply (u : L × ConjSpace E L) :
    (evenUnitaryFrob E L).1 u =
      (((ConjSpace.toConj E L).symm u.2) ^ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)),
        ConjSpace.toConj E L (u.1 ^ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)))) :=
  Prod.ext (qFrobEquiv_apply E L _) (congrArg (ConjSpace.toConj E L) (qFrobEquiv_apply E L _))

theorem evenUnitaryFrob_pow_two_mul_apply (k : ℕ) (u : L × ConjSpace E L) :
    ((evenUnitaryFrob E L).1 ^ (2 * k)) u =
      (u.1 ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k)),
        ConjSpace.toConj E L (((ConjSpace.toConj E L).symm u.2) ^
          (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k)))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ', pow_succ', mul_apply_eq_comp,
      mul_apply_eq_comp, ih]
    simp only [evenUnitaryFrob_apply, AddEquiv.symm_apply_apply, ← pow_mul]
    exact Prod.ext (by rw [← pow_succ, ← pow_succ]) (congrArg _ (by rw [← pow_succ, ← pow_succ]))

theorem evenUnitaryFrob_pow_two_mul_add_one_apply (k : ℕ) (u : L × ConjSpace E L) :
    ((evenUnitaryFrob E L).1 ^ (2 * k + 1)) u =
      (((ConjSpace.toConj E L).symm u.2) ^
          (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k + 1)),
        ConjSpace.toConj E L (u.1 ^
          (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k + 1)))) := by
  rw [pow_succ', mul_apply_eq_comp, evenUnitaryFrob_pow_two_mul_apply]
  simp only [evenUnitaryFrob_apply, AddEquiv.symm_apply_apply, ← pow_mul]
  exact Prod.ext (by rw [← pow_succ]) (congrArg _ (by rw [← pow_succ]))

/-- The Frobenius swap `evenUnitaryFrob E L` has order `2 * [L : E]`. -/
theorem orderOf_evenUnitaryFrob : orderOf (evenUnitaryFrob E L) = 2 * Module.finrank E L := by
  have hm_pos : 0 < Module.finrank E L := Module.finrank_pos
  refine (orderOf_eq_iff (by omega)).mpr ⟨?_, fun j hj hpos h1 ↦ ?_⟩
  · ext u
    · change (((evenUnitaryFrob E L).1 ^ (2 * Module.finrank E L)) u).1 = u.1
      rw [evenUnitaryFrob_pow_two_mul_apply, ← natCard_L_eq E L]
      let _ := Fintype.ofFinite L; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card u.1
    · change (((evenUnitaryFrob E L).1 ^ (2 * Module.finrank E L)) u).2 = u.2
      rw [evenUnitaryFrob_pow_two_mul_apply, ← natCard_L_eq E L]
      let _ := Fintype.ofFinite L; dsimp only
      rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
      exact (ConjSpace.toConj E L).apply_symm_apply u.2
  · rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hsub : (⊤ : IntermediateField E L) ≤ IntermediateField.frobeniusPow E L k := fun x _ ↦
        IntermediateField.mem_frobeniusPow.mpr (by
          have hx := congrArg Prod.fst (DFunLike.congr_fun (congrArg Subtype.val h1) (x, 0))
          rw [Subgroup.coe_pow, ← two_mul, evenUnitaryFrob_pow_two_mul_apply] at hx
          simpa [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
            (σ := starRingEnd E), ← pow_mul] using hx)
      have hdeg := Submodule.finrank_mono (show (⊤ : IntermediateField E L).toSubmodule ≤
        (IntermediateField.frobeniusPow E L k).toSubmodule from hsub)
      change Module.finrank E (⊤ : IntermediateField E L) ≤
        Module.finrank E (IntermediateField.frobeniusPow E L k) at hdeg
      rw [IntermediateField.finrank_top', IntermediateField.finrank_frobeniusPow] at hdeg
      have := Nat.gcd_le_left (Module.finrank E L) (by omega : 0 < k); omega
    · have hx := congrArg Prod.fst (DFunLike.congr_fun (congrArg Subtype.val h1) (1, 0))
      rw [Subgroup.coe_pow, evenUnitaryFrob_pow_two_mul_add_one_apply] at hx
      have hq0 : 0 < Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) :=
        Nat.zero_lt_of_lt (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
          (σ := starRingEnd E))
      simp only [map_zero, zero_pow (pow_ne_zero _ hq0.ne'), Subgroup.coe_one] at hx
      exact zero_ne_one hx

/-- Conjugating `evenUnitarySingerHom E L a` by `evenUnitaryFrob E L` raises `a` to `-q`. -/
theorem evenUnitaryFrob_conj_singer (a : Lˣ) :
    evenUnitaryFrob E L * evenUnitarySingerHom E L a * (evenUnitaryFrob E L)⁻¹ =
      evenUnitarySingerHom E L
        (a ^ (-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ))) := by
  apply mul_inv_eq_of_eq_mul; ext u
  · simp only [Subgroup.coe_mul, mul_apply_eq_comp, evenUnitaryFrob_apply,
      evenUnitarySingerHom_apply, AddEquiv.symm_apply_apply, mul_pow, Units.val_inv_eq_inv_val,
      zpow_neg, zpow_natCast, inv_pow, Units.val_pow_eq_pow_val]
  · simp only [Subgroup.coe_mul, mul_apply_eq_comp, evenUnitaryFrob_apply,
      evenUnitarySingerHom_apply, AddEquiv.symm_apply_apply, mul_pow, Units.val_inv_eq_inv_val,
      zpow_neg, zpow_natCast, inv_inv, Units.val_pow_eq_pow_val]

private lemma evenUnitaryFrob_pow_mul_singer (s : ℕ) (a : Lˣ) :
    evenUnitaryFrob E L ^ s * evenUnitarySingerHom E L a =
      evenUnitarySingerHom E L
        (a ^ ((-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ)) ^ s)) *
        evenUnitaryFrob E L ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc,
      eq_mul_of_mul_inv_eq (evenUnitaryFrob_conj_singer E L _), mul_assoc, ← pow_succ',
      ← zpow_mul, ← pow_succ]

/-- The even-degree unitary Singer normalizer `Sin_{2m}^-(q) ⋊ ⟨φ⟩`. -/
noncomputable def evenUnitarySingerNormalizer :
    Subgroup (hermitianUnitarySubgroup (evenUnitaryForm E L)) :=
  evenUnitarySinger E L ⊔ Subgroup.zpowers (evenUnitaryFrob E L)

lemma evenUnitarySingerNormalizer_def :
    evenUnitarySingerNormalizer E L =
      evenUnitarySinger E L ⊔ Subgroup.zpowers (evenUnitaryFrob E L) := rfl

/-- Unique semidirect representation in `evenUnitarySingerNormalizer E L`. -/
theorem evenUnitarySingerNormalizer_existsUnique_rep
    {h : hermitianUnitarySubgroup (evenUnitaryForm E L)}
    (hh : h ∈ evenUnitarySingerNormalizer E L) :
    ∃! p : Lˣ × Fin (2 * Module.finrank E L),
      evenUnitarySingerHom E L p.1 * evenUnitaryFrob E L ^ p.2.1 = h := by
  have hn_pos : 0 < 2 * Module.finrank E L := by have := Module.finrank_pos (R := E) (M := L); omega
  obtain ⟨p, hp⟩ := semidirect_exists_rep (evenUnitarySingerHom E L) (evenUnitaryFrob E L)
    hn_pos (orderOf_evenUnitaryFrob E L)
    (fun a ↦ ⟨_, eq_mul_of_mul_inv_eq (evenUnitaryFrob_conj_singer E L a)⟩) hh
  refine ⟨p, hp, fun p' hp' ↦ ?_⟩
  have heq := hp'.trans hp.symm
  have h10 := DFunLike.congr_fun (congrArg Subtype.val heq) (1, 0)
  have hq0 : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ≠ 0 :=
    (Nat.zero_lt_of_lt (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
      (σ := starRingEnd E))).ne'
  have ha : p'.1 = p.1 := by
    rcases Nat.even_or_odd p'.2.1 with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
      rcases Nat.even_or_odd p.2.1 with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
    · rw [hk₁, hk₂, ← two_mul, ← two_mul] at h10
      exact Units.ext (by simpa [Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_pow,
        evenUnitaryFrob_pow_two_mul_apply] using congrArg Prod.fst h10)
    · rw [hk₁, hk₂, ← two_mul] at h10
      have hf := congrArg Prod.fst h10
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, evenUnitarySingerHom_apply, Subgroup.coe_pow,
        evenUnitaryFrob_pow_two_mul_apply, evenUnitaryFrob_pow_two_mul_add_one_apply, one_pow,
        mul_one, map_zero, zero_pow (pow_ne_zero _ hq0), mul_zero] at hf
      exact absurd hf p'.1.ne_zero
    · rw [hk₁, hk₂, ← two_mul] at h10
      have hf := congrArg Prod.fst h10
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, evenUnitarySingerHom_apply, Subgroup.coe_pow,
        evenUnitaryFrob_pow_two_mul_apply, evenUnitaryFrob_pow_two_mul_add_one_apply, one_pow,
        mul_one, map_zero, zero_pow (pow_ne_zero _ hq0), mul_zero] at hf
      exact absurd hf.symm p.1.ne_zero
    · rw [hk₁, hk₂] at h10
      exact inv_injective (Units.ext (by
        simpa [Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_pow,
          evenUnitaryFrob_pow_two_mul_add_one_apply] using
          congrArg (fun x : L × ConjSpace E L ↦ (ConjSpace.toConj E L).symm x.2) h10))
  exact Prod.ext ha (fin_eq_of_pow_eq (orderOf_evenUnitaryFrob E L) (mul_left_cancel (ha ▸ heq)))

/-- `Nat.card (evenUnitarySingerNormalizer E L) = 2 * [L : E] * (q ^ (2 * [L : E]) - 1)`. -/
theorem natCard_evenUnitarySingerNormalizer :
    Nat.card (evenUnitarySingerNormalizer E L) =
      2 * Module.finrank E L *
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
          (2 * Module.finrank E L) - 1) := by
  rw [semidirect_card (evenUnitarySingerHom E L) (evenUnitaryFrob E L)
    (evenUnitarySingerNormalizer_def E L)
    (fun _ hh ↦ evenUnitarySingerNormalizer_existsUnique_rep E L hh),
    Nat.card_units, natCard_L_eq E L]

private lemma evenUnitary_pow_eq_one_unpack {a : Lˣ} {j r : ℕ}
    (h1 : (evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j) ^ r = 1) :
    a ^ (∑ i ∈ Finset.range r,
        (-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ)) ^ (j * i)) = 1 ∧
      2 * Module.finrank E L ∣ j * r := by
  have hn_pos : 0 < 2 * Module.finrank E L := by have := Module.finrank_pos (R := E) (M := L); omega
  have hpow : ∀ k : ℕ, (evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j) ^ k =
      evenUnitarySingerHom E L (a ^ (∑ i ∈ Finset.range k,
        (-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ)) ^ (j * i))) *
        evenUnitaryFrob E L ^ (j * k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, mul_assoc, ← mul_assoc (evenUnitaryFrob E L ^ (j * k)),
        evenUnitaryFrob_pow_mul_singer E L (j * k) a, ← mul_assoc, ← mul_assoc, ← map_mul,
        ← zpow_add, Finset.sum_range_succ, mul_assoc, ← pow_add, ← Nat.mul_succ]
  rw [hpow] at h1
  have hfmod : evenUnitaryFrob E L ^ (j * r) =
      evenUnitaryFrob E L ^ ((j * r) % (2 * Module.finrank E L)) := by
    conv_lhs => rw [← Nat.div_add_mod (j * r) (2 * Module.finrank E L)]
    rw [pow_add, pow_mul, ← orderOf_evenUnitaryFrob E L, pow_orderOf_eq_one, one_pow, one_mul]
  rw [hfmod] at h1
  have hu := (evenUnitarySingerNormalizer_existsUnique_rep E L
    (evenUnitarySingerNormalizer E L).one_mem).unique
    (y₁ := (_, ⟨(j * r) % (2 * Module.finrank E L), Nat.mod_lt _ hn_pos⟩))
    (y₂ := (1, ⟨0, hn_pos⟩)) h1 (by simp)
  exact ⟨congrArg Prod.fst hu, Nat.dvd_of_mod_eq_zero (congrArg (fun p ↦ p.2.1) hu)⟩

/-- Prime-order normal form in `evenUnitarySingerNormalizer E L`: for prime `r ∣ 2 * [L : E]`,
the exponent `t` is divisible by `(-q) ^ (2 * [L : E] / r) - 1`. -/
theorem evenUnitarySingerNormalizer_prime_order
    {θ : Lˣ} (hθ : ∀ x : Lˣ, x ∈ Subgroup.zpowers θ)
    {t : ℤ} {j r : ℕ} (hj : j < 2 * Module.finrank E L) (hr : r.Prime)
    (hrn : r ∣ 2 * Module.finrank E L)
    (hord : orderOf (evenUnitarySingerHom E L (θ ^ t) * evenUnitaryFrob E L ^ j) = r) :
    ∃ j₁ : ℤ, t = j₁ *
      ((-(Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) : ℤ)) ^
        (2 * Module.finrank E L / r) - 1) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hn_pos : 0 < 2 * Module.finrank E L := by have := Module.finrank_pos (R := E) (M := L); omega
  obtain ⟨ha_pow, hnjr⟩ := evenUnitary_pow_eq_one_unpack E L
    (hord ▸ pow_orderOf_eq_one (evenUnitarySingerHom E L (θ ^ t) * evenUnitaryFrob E L ^ j))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hev : (-(q : ℤ)) ^ (2 * Module.finrank E L) = (q : ℤ) ^ (2 * Module.finrank E L) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hθ_ord : orderOf θ = ((-(q : ℤ)) ^ (2 * Module.finrank E L) - 1).natAbs := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_units, natCard_L_eq E L, hev]
    have hle : 1 ≤ q ^ (2 * Module.finrank E L) := Nat.one_le_pow _ _ (by omega)
    rw [show (q : ℤ) ^ (2 * Module.finrank E L) - 1 =
        ((q ^ (2 * Module.finrank E L) - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one], Int.natAbs_natCast]
  have hΦ : ∑ k ∈ Finset.range r, ((-(q : ℤ)) ^ (2 * Module.finrank E L / r)) ^ k ≠ 0 := fun h0 ↦ by
    have hm := geom_sum_mul ((-(q : ℤ)) ^ (2 * Module.finrank E L / r)) r
    rw [h0, zero_mul, ← pow_mul, Nat.div_mul_cancel hrn, hev] at hm
    have : (1 : ℤ) < (q : ℤ) ^ (2 * Module.finrank E L) := by
      exact_mod_cast one_lt_pow₀ hq hn_pos.ne'
    linarith
  exact prime_order_exponent_dvd hr hrn hj hnjr (Nat.coprime_one_left r) hΦ hθ_ord
    (by simpa only [one_mul] using ha_pow)

/-- Fixed-point dimension dichotomy in the even-degree unitary Singer normalizer: a prime-order
element `h` of order `r` has fixed-point `E`-dimension either `0` or `2 * [L : E] / r`. -/
theorem evenUnitarySingerNormalizer_finrank_fixed_eq_zero_or_div
    {h : hermitianUnitarySubgroup (evenUnitaryForm E L)}
    (hh : h ∈ evenUnitarySingerNormalizer E L) {r : ℕ} (hr : r.Prime) (hord : orderOf h = r) :
    Module.finrank E (LinearMap.ker (h.1.toLinearMap - LinearMap.id)) = 0 ∨
      (r ∣ 2 * Module.finrank E L ∧
        Module.finrank E (LinearMap.ker (h.1.toLinearMap - LinearMap.id)) =
          2 * Module.finrank E L / r) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  obtain ⟨⟨a, j⟩, rfl, _⟩ := evenUnitarySingerNormalizer_existsUnique_rep E L hh
  obtain ⟨ha_pow, hnjr⟩ := evenUnitary_pow_eq_one_unpack E L
    (hord ▸ pow_orderOf_eq_one (evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j.1))
  rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : j.1 = 2 * k := by omega
    by_cases hk0 : k = 0
    · left
      have hj0 : j.1 = 0 := by omega
      have ha1 : a ≠ 1 := by
        rintro rfl; rw [hj0, map_one, pow_zero, mul_one, orderOf_one] at hord
        exact hr.ne_one hord.symm
      have hbot : LinearMap.ker ((evenUnitarySingerHom E L a *
          evenUnitaryFrob E L ^ j.1).1.toLinearMap - LinearMap.id) = ⊥ :=
        eq_bot_iff.mpr fun u hu ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
          LinearEquiv.coe_toLinearMap, hj0, pow_zero, mul_one, evenUnitarySingerHom_apply] at hu
        have h1 : ((a : L) - 1) * u.1 = 0 := by linear_combination congrArg Prod.fst hu
        have h2 : (((a⁻¹ : Lˣ) : L) - 1) * (ConjSpace.toConj E L).symm u.2 = 0 := by
          have hs := congrArg (fun x : L × ConjSpace E L ↦ (ConjSpace.toConj E L).symm x.2) hu
          simp only [AddEquiv.symm_apply_apply] at hs; linear_combination hs
        exact (Submodule.mem_bot E).mpr (Prod.ext
          ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h)))
          ((ConjSpace.toConj E L).symm.injective (by
            simpa using (mul_eq_zero.mp h2).resolve_left
              (sub_ne_zero.mpr fun h ↦ ha1 (inv_injective (Units.ext h))))))
      rw [hbot, finrank_bot]
    · let σ : Gal(L/E) := qSqFrobAlgEquiv E L ^ k
      let W₁ := PaperLib.SemilinearGroup.fixedSubmodule E a σ
      let W₂ := PaperLib.SemilinearGroup.fixedSubmodule E a⁻¹ σ
      have hker_mem (u : L × ConjSpace E L) :
          u ∈ LinearMap.ker ((evenUnitarySingerHom E L a *
            evenUnitaryFrob E L ^ j.1).1.toLinearMap - LinearMap.id) ↔
            u.1 ∈ W₁ ∧ (ConjSpace.toConj E L).symm u.2 ∈ W₂ := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
          LinearEquiv.coe_toLinearMap, h2k, Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_pow,
          evenUnitaryFrob_pow_two_mul_apply, evenUnitarySingerHom_apply, Prod.ext_iff]
        simp only [W₁, W₂, PaperLib.SemilinearGroup.mem_fixedSubmodule_iff, σ,
          qSqFrobAlgEquiv_pow_apply, ← (ConjSpace.toConj E L).symm.injective.eq_iff,
          AddEquiv.symm_apply_apply]
      let hker_iso : LinearMap.ker ((evenUnitarySingerHom E L a *
          evenUnitaryFrob E L ^ j.1).1.toLinearMap - LinearMap.id) ≃ₗ[E] W₁ × ConjSpace E W₂ :=
        { toFun := fun ⟨u, hu⟩ ↦ (⟨u.1, ((hker_mem u).mp hu).1⟩,
            ConjSpace.toConj E W₂ ⟨(ConjSpace.toConj E L).symm u.2, ((hker_mem u).mp hu).2⟩)
          invFun := fun ⟨v₁, v₂⟩ ↦
            ⟨(v₁.1, ConjSpace.toConj E L ((ConjSpace.toConj E W₂).symm v₂).1),
             (hker_mem _).mpr ⟨v₁.2, by simp⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (by simp))
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Subtype.ext rfl) (by simp)
          map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) rfl
          map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl)
            ((ConjSpace.toConj E W₂).symm.injective (Subtype.ext rfl)) }
      rw [LinearEquiv.finrank_eq hker_iso, Module.finrank_prod, ConjSpace.finrank_eq]
      have hinv_fix (b : Lˣ) {v : L} (hv0 : v ≠ 0) (hv : (b : L) * σ v = v) :
          ((b⁻¹ : Lˣ) : L) * σ v⁻¹ = v⁻¹ := by
        rw [map_inv₀]; exact mul_right_cancel₀ hv0 <| by
          rw [inv_mul_cancel₀ hv0]
          calc ((b⁻¹ : Lˣ) : L) * (σ v)⁻¹ * v = ((b⁻¹ : Lˣ) : L) * (σ v)⁻¹ * ((b : L) * σ v) := by
                rw [hv]
            _ = (((b⁻¹ : Lˣ) : L) * (b : L)) * ((σ v)⁻¹ * σ v) := by ring
            _ = 1 := by rw [Units.inv_mul, inv_mul_cancel₀ ((map_ne_zero σ).mpr hv0), mul_one]
      by_cases hW1 : W₁ = ⊥
      · left
        have hW2 : W₂ = ⊥ := eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot E).mpr <| by
          by_contra hv0
          have hm : v⁻¹ ∈ W₁ := by
            simpa [W₁] using
              hinv_fix a⁻¹ hv0 ((PaperLib.SemilinearGroup.mem_fixedSubmodule_iff E).mp hv)
          rw [hW1, Submodule.mem_bot] at hm; exact inv_ne_zero hv0 hm
        rw [hW1, hW2, finrank_bot, add_zero]
      · right
        have hW2_ne : W₂ ≠ ⊥ := fun hW2 ↦ by
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW1
          have hm : v⁻¹ ∈ W₂ := (PaperLib.SemilinearGroup.mem_fixedSubmodule_iff E).mpr
            (hinv_fix a hv0 ((PaperLib.SemilinearGroup.mem_fixedSubmodule_iff E).mp hv))
          rw [hW2, Submodule.mem_bot] at hm; exact inv_ne_zero hv0 hm
        have hσ_ord : orderOf σ = r :=
          ((Nat.dvd_prime hr).mp (orderOf_dvd_iff_pow_eq_one.mpr <| by
            rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, orderOf_qSqFrobAlgEquiv]
            rw [h2k, mul_assoc] at hnjr; exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hnjr)
          ).resolve_left fun h1 ↦ hk0 (Nat.eq_zero_of_dvd_of_lt
            (orderOf_qSqFrobAlgEquiv E L ▸
              orderOf_dvd_iff_pow_eq_one.mpr (orderOf_eq_one_iff.mp h1))
            (by omega))
        have h1 := PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_div_orderOf E hW1
        have h2 := PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_div_orderOf E hW2_ne
        rw [hσ_ord] at h1 h2
        exact ⟨dvd_mul_of_dvd_right h1.1 2,
          by rw [h1.2, h2.2, ← two_mul, ← Nat.mul_div_assoc 2 h1.1]⟩
  · right
    have h2_dvd_r : 2 ∣ r :=
      (by rw [Nat.coprime_two_left, hk]; exact ⟨k, rfl⟩ : Nat.Coprime 2 j.1).dvd_of_dvd_mul_left
        ((dvd_mul_right 2 _).trans hnjr)
    obtain rfl : r = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2_dvd_r).symm
    have hj_eq : j.1 = Module.finrank E L := by
      have hm_dvd : Module.finrank E L ∣ j.1 := by
        rw [mul_comm j.1 2] at hnjr; exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hnjr
      obtain ⟨c, hc⟩ := hm_dvd; have : c = 1 := by nlinarith [j.2]
      rw [hc, this, mul_one]
    have hm_odd : Odd (Module.finrank E L) := by rw [← hj_eq, hk]; exact ⟨k, rfl⟩
    have ha_qm : (a : L) ^ (q ^ Module.finrank E L) = (a : L) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero,
        mul_one, hj_eq] at ha_pow
      rw [show (-(q : ℤ)) ^ Module.finrank E L = -((q ^ Module.finrank E L : ℕ) : ℤ) by
        rw [hm_odd.neg_pow]; push_cast; rfl, ← sub_eq_add_neg, zpow_sub, zpow_one, zpow_natCast]
        at ha_pow
      exact (congrArg Units.val (eq_of_mul_inv_eq_one ha_pow)).symm
    have hpowL (x : L) : x ^ Nat.card L = x := by
      let _ := Fintype.ofFinite L; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
    let eW : ConjSpace E L ≃ₗ[E]
        LinearMap.ker ((evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j.1).1.toLinearMap -
          LinearMap.id) :=
      { toFun := fun u₂ ↦
          ⟨((a : L) * ((ConjSpace.toConj E L).symm u₂) ^ (q ^ Module.finrank E L), u₂), by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
              LinearEquiv.coe_toLinearMap, hk, Subgroup.coe_mul, mul_apply_eq_comp,
              Subgroup.coe_pow, evenUnitaryFrob_pow_two_mul_add_one_apply,
              evenUnitarySingerHom_apply, ← hk, hj_eq]
            refine Prod.ext rfl ?_
            simp only [AddEquiv.symm_apply_apply, mul_pow]
            rw [show (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
              Module.finrank E L) = (a : L) from ha_qm, ← pow_mul, ← pow_add, ← two_mul,
              show q ^ (2 * Module.finrank E L) = Nat.card L from (natCard_L_eq E L).symm,
              hpowL, ← mul_assoc, Units.inv_mul, one_mul, (ConjSpace.toConj E L).apply_symm_apply]⟩
        invFun := fun u ↦ u.1.2, left_inv := fun _ ↦ rfl
        right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
            LinearEquiv.coe_toLinearMap, hk, Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_pow,
            evenUnitaryFrob_pow_two_mul_add_one_apply, evenUnitarySingerHom_apply,
            ← hk, hj_eq] at hu
          exact Prod.ext (by simpa only [q] using congrArg Prod.fst hu) rfl
        map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (by
          simp only [Submodule.coe_add, Prod.fst_add, map_add, q]
          rw [← qFrobEquiv_pow_apply E L, ← qFrobEquiv_pow_apply E L, ← qFrobEquiv_pow_apply E L,
            map_add, mul_add]) rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (by
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Prod.smul_fst,
            ConjSpace.symm_toConj_smul]
          rw [Algebra.smul_def, Algebra.smul_def, ← qFrobEquiv_pow_apply E L, map_mul,
            odd_qFrob_algebraMap E L hm_odd, star_star, mul_left_comm, qFrobEquiv_pow_apply]) rfl }
    exact ⟨dvd_mul_right 2 _, by
      rw [← LinearEquiv.finrank_eq eW, ConjSpace.finrank_eq, Nat.mul_div_right _ (by omega)]⟩

/-- Coprime-order conjugacy bound: `y ∈ evenUnitarySinger E L` of prime order `r ∤ 2 * [L : E]`
has at most `2 * [L : E]` conjugates in `evenUnitarySingerNormalizer E L`. -/
theorem evenUnitarySinger_natCard_isConj_inter_le
    {y : hermitianUnitarySubgroup (evenUnitaryForm E L)}
    (hy : y ∈ evenUnitarySinger E L) {r : ℕ} (hr : r.Prime)
    (hrn : ¬ r ∣ 2 * Module.finrank E L) (hord : orderOf y = r) :
    Nat.card {x : hermitianUnitarySubgroup (evenUnitaryForm E L) |
      x ∈ (evenUnitarySingerNormalizer E L :
        Set (hermitianUnitarySubgroup (evenUnitaryForm E L))) ∧ IsConj y x} ≤
      2 * Module.finrank E L := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hn_pos : 0 < 2 * Module.finrank E L := by have := Module.finrank_pos (R := E) (M := L); omega
  have : NeZero (2 * Module.finrank E L) := ⟨hn_pos.ne'⟩
  refine semidirect_natCard_isConj_inter_le (evenUnitarySingerHom E L) (evenUnitaryFrob E L)
    (evenUnitarySingerNormalizer_def E L) (orderOf_evenUnitaryFrob E L) hr hrn
    (fun s a ↦ ⟨_, evenUnitaryFrob_pow_mul_singer E L s a⟩)
    (fun _ hh ↦ evenUnitarySingerNormalizer_existsUnique_rep E L hh) hy hord ?_
  rintro _ ⟨b, rfl⟩ hconj; obtain ⟨a, rfl⟩ := hy; obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  let Ta : Module.End E (L × ConjSpace E L) := (evenUnitarySingerHom E L a).1.toLinearMap
  let Tb : Module.End E (L × ConjSpace E L) := (evenUnitarySingerHom E L b).1.toLinearMap
  have hconj_end : g.1.conjAlgEquiv E Ta = Tb := LinearMap.ext fun u ↦ by
    simpa [Ta, Tb, LinearEquiv.conjAlgEquiv_apply] using
      DFunLike.congr_fun (congrArg Subtype.val hg) u
  have haeval_apply (x : Lˣ) (p : Polynomial E) (u : L × ConjSpace E L) :
      (Polynomial.aeval (evenUnitarySingerHom E L x).1.toLinearMap p) u =
        (Polynomial.aeval (x : L) p * u.1, ConjSpace.toConj E L ((qFrobEquiv E L).symm
          (Polynomial.aeval ((x ^ (-(q : ℤ)) : Lˣ) : L) p) * (ConjSpace.toConj E L).symm u.2)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul, Prod.mk_add_mk]
    | monomial k c =>
      have hpow (s : ℕ) (w : L × ConjSpace E L) :
          (((evenUnitarySingerHom E L x).1.toLinearMap) ^ s) w =
            ((x : L) ^ s * w.1, ConjSpace.toConj E L
              (((x⁻¹ : Lˣ) : L) ^ s * (ConjSpace.toConj E L).symm w.2)) := by
        induction s with
        | zero => simp
        | succ s ihs => rw [pow_succ', mul_apply_eq_comp, ihs]; simp [pow_succ', mul_assoc]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        mul_apply_eq_comp, show ∀ v, (algebraMap E (Module.End E (L × ConjSpace E L)) c) v = c • v
          from fun _ ↦ rfl, hpow, Prod.smul_mk]
      refine Prod.ext (by simp [Algebra.smul_def, mul_assoc]) ?_
      have hqinv : (qFrobEquiv E L).symm (algebraMap E L c * ((x ^ (-(q : ℤ)) : Lˣ) : L) ^ k) =
          algebraMap E L (star c) * ((x⁻¹ : Lˣ) : L) ^ k := (qFrobEquiv E L).injective <| by
        rw [RingEquiv.apply_symm_apply, map_mul, qFrobEquiv_algebraMap, star_star, map_pow,
          qFrobEquiv_apply, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast,
          Units.val_inv_eq_inv_val]; simp only [inv_pow]; rfl
      rw [hqinv]
      exact (ConjSpace.toConj E L).symm.injective (by simp [Algebra.smul_def, mul_assoc])
  let f : Polynomial E := minpoly E (a : L) * minpoly E ((a ^ (-(q : ℤ)) : Lˣ) : L)
  have hfTb : Polynomial.aeval Tb f = 0 := by
    rw [← hconj_end, Polynomial.aeval_algHom_apply (g.1.conjAlgEquiv E)]
    have hfTa : Polynomial.aeval Ta f = 0 := LinearMap.ext fun u ↦ by
      rw [LinearMap.zero_apply, haeval_apply]
      exact Prod.ext (by simp [f, map_mul, minpoly.aeval]) (by simp [f, map_mul, minpoly.aeval])
    rw [hfTa, map_zero]
  have hv := congrArg Prod.fst (LinearMap.congr_fun hfTb (1, 0))
  rw [haeval_apply, mul_one, LinearMap.zero_apply, Prod.fst_zero, map_mul] at hv
  rcases mul_eq_zero.mp hv with h1 | h2
  · obtain ⟨k, _, hba⟩ := eq_pow_of_minpoly_root h1
    refine ⟨evenUnitaryFrob E L ^ (2 * k),
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ _), ?_⟩
    rw [mul_inv_eq_of_eq_mul (evenUnitaryFrob_pow_mul_singer E L (2 * k) a)]
    congr 1; exact Units.ext (by
      rw [show (-(q : ℤ)) ^ (2 * k) = ((q ^ (2 * k) : ℕ) : ℤ) by
        rw [pow_mul, neg_sq, ← pow_mul]; norm_cast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact hba.symm)
  · obtain ⟨k, _, hba⟩ := eq_pow_of_minpoly_root h2
    refine ⟨evenUnitaryFrob E L ^ (2 * k + 1),
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ _), ?_⟩
    rw [mul_inv_eq_of_eq_mul (evenUnitaryFrob_pow_mul_singer E L (2 * k + 1) a)]
    congr 1; exact Units.ext (by
      rw [show (-(q : ℤ)) ^ (2 * k + 1) = (-(q : ℤ)) * ((q ^ (2 * k) : ℕ) : ℤ) by
        rw [pow_succ', pow_mul, neg_sq, ← pow_mul]; norm_cast, zpow_mul, zpow_natCast,
        Units.val_pow_eq_pow_val]; exact hba.symm)
end EvenUnitaryModel
end SingerCycle
