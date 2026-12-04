module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Induced

import CslibFrontier.Foundations.Algebra.Covering.Gauge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen Preordered Commutative Semirings and Asymptotic Spectral Duality

Given a commutative semiring `S` equipped with a preorder `≤`, a *Strassen preorder*
(`PaperLib.IsStrassenPreorder`) is a preorder compatible with addition and multiplication whose
natural-number embedding `(· : ℕ → S)` reflects and preserves order and makes every nonzero element
an order unit up to positive natural multiples.

Under standard Lean axioms, this module develops the asymptotic spectrum `PaperLib.SpectralPoint S`
of monotone semiring homomorphisms `S → ℝ_{\ge 0}` and proves Strassen's Asymptotic Spectral Duality
Theorem:

1. **Compactness and nonemptiness** (`PaperLib.StrassenPreorder.compactSpace_spectralPoint`,
   `PaperLib.StrassenPreorder.nonempty_spectralPoint`): `SpectralPoint S` is a nonempty compact
   topological space in the topology of pointwise convergence.
2. **Asymptotic restriction duality** (`PaperLib.StrassenPreorder.asymptoticLe_iff_forall_le`):
   for all `a, b : S`, asymptotic restriction `AsymptoticLe a b` holds if and only if `φ a ≤ φ b`
   for every `φ : SpectralPoint S`.
3. **Asymptotic rank duality and attainment**
   (`PaperLib.StrassenPreorder.isGreatest_spectralPoint_eval`,
   `PaperLib.StrassenPreorder.asymptoticRank_eq_iSup`): whenever `a = 0 ∨ (1 : S) ≤ a`, the Fekete
   limit `asymptoticRank a` of `abstractRank (a ^ n) ^ (1 / n)` is the attained maximum of `φ a`
   over `φ : SpectralPoint S`.

## Main definitions

- `PaperLib.IsStrassenPreorder`: Strassen preorder typeclass on a preordered commutative semiring.
- `PaperLib.SpectralPoint`: monotone semiring homomorphisms `S → ℝ` with nonnegative values.
- `PaperLib.StrassenPreorder.abstractRank`: minimal `r : ℕ` with `a ≤ (r : S)`.
- `PaperLib.StrassenPreorder.asymptoticRank`: Fekete limit `lim_{n → ∞} abstractRank (a ^ n)^(1/n)`.
- `PaperLib.StrassenPreorder.AsymptoticLe`: subexponential asymptotic restriction `a ≲ b`.

## Main results

- `PaperLib.StrassenPreorder.zero_le`: `0 ≤ x` holds automatically for every `x : S`.
- `PaperLib.StrassenPreorder.catalyst_cancel`: multiplicative catalyst cancellation
  `1 ≤ z → z * x ≤ z * y → x ^ L ≤ z * y ^ L`.
- `PaperLib.StrassenPreorder.tendsto_asymptoticRank`: Fekete convergence of `n`-th roots of
  `abstractRank (a ^ n)` to `asymptoticRank a`.
- `PaperLib.StrassenPreorder.compactSpace_spectralPoint`,
  `PaperLib.StrassenPreorder.nonempty_spectralPoint`: compactness and nonemptiness of the spectrum.
- `PaperLib.StrassenPreorder.asymptoticLe_iff_forall_le`: Strassen's asymptotic restriction duality.
- `PaperLib.StrassenPreorder.isGreatest_spectralPoint_eval`,
  `PaperLib.StrassenPreorder.asymptoticRank_eq_iSup`: Strassen's asymptotic rank duality.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
  doi:10.1515/crll.1988.384.102
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications, and extensions*, survey
  monograph, 2026.
-/

public section

universe u

namespace PaperLib

/-- A preorder on a commutative semiring `S` is a *Strassen preorder* if the natural-number map
`ℕ → S` embeds order-isomorphically, addition and multiplication are monotone, and every nonzero
element absorbs every element up to a positive natural multiple. -/
class IsStrassenPreorder (S : Type u) [CommSemiring S] [Preorder S] : Prop where
  /-- Natural-number multiples of `1` reflect and preserve the order on `ℕ`. -/
  natCast_le_natCast_iff : ∀ r s : ℕ, (r : S) ≤ (s : S) ↔ r ≤ s
  /-- Addition on the right preserves the preorder. -/
  add_le_add_right : ∀ a b : S, a ≤ b → ∀ c : S, a + c ≤ b + c
  /-- Multiplication on the right preserves the preorder. -/
  mul_le_mul_right : ∀ a b : S, a ≤ b → ∀ c : S, a * c ≤ b * c
  /-- Every nonzero element `b` bounds any element `a` up to a positive natural multiple. -/
  exists_le_natCast_mul : ∀ {a b : S}, b ≠ 0 → ∃ r : ℕ, 1 ≤ r ∧ a ≤ (r : S) * b

/-- An element of the *asymptotic spectrum* of a preordered commutative semiring `S`: a monotone
map `S → ℝ` taking nonnegative values and preserving `0`, `1`, `+`, and `*`. -/
@[ext]
structure SpectralPoint (S : Type u) [CommSemiring S] [Preorder S] where
  /-- Underlying evaluation function `S → ℝ`. -/
  toFun : S → ℝ
  /-- Spectral evaluations are nonnegative. -/
  nonneg' : ∀ a, 0 ≤ toFun a
  /-- Normalization at `0`. -/
  map_zero' : toFun 0 = 0
  /-- Normalization at `1`. -/
  map_one' : toFun 1 = 1
  /-- Additivity across semiring addition. -/
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  /-- Multiplicativity across semiring multiplication. -/
  map_mul' : ∀ a b, toFun (a * b) = toFun a * toFun b
  /-- Monotonicity with respect to the preorder on `S`. -/
  monotone' : Monotone toFun

namespace SpectralPoint

variable {S : Type u} [CommSemiring S] [Preorder S]

instance instFunLike : FunLike (SpectralPoint S) S ℝ where
  coe := SpectralPoint.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise convergence topology on `SpectralPoint S`, induced from `S → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (SpectralPoint S) :=
  TopologicalSpace.induced (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) inferInstance

theorem continuous_eval (a : S) : Continuous (fun φ : SpectralPoint S ↦ φ a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem apply_nonneg (φ : SpectralPoint S) (a : S) : 0 ≤ φ a := φ.nonneg' a

@[simp]
theorem map_zero (φ : SpectralPoint S) : φ 0 = 0 := φ.map_zero'

@[simp]
theorem map_one (φ : SpectralPoint S) : φ 1 = 1 := φ.map_one'

@[simp]
theorem map_add (φ : SpectralPoint S) (a b : S) : φ (a + b) = φ a + φ b := φ.map_add' a b

@[simp]
theorem map_mul (φ : SpectralPoint S) (a b : S) : φ (a * b) = φ a * φ b := φ.map_mul' a b

theorem apply_mono (φ : SpectralPoint S) {a b : S} (h : a ≤ b) : φ a ≤ φ b := φ.monotone' h

@[simp]
theorem map_pow (φ : SpectralPoint S) (a : S) (n : ℕ) : φ (a ^ n) = (φ a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, φ.map_mul, ih]

@[simp]
theorem map_natCast (φ : SpectralPoint S) (n : ℕ) : φ (n : S) = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

theorem map_sum {ι : Type*} (φ : SpectralPoint S) (s : Finset ι) (f : ι → S) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, φ.map_add, ih, Finset.sum_insert hi]

theorem apply_pos_of_ne_zero [IsStrassenPreorder S] (φ : SpectralPoint S) {b : S} (hb : b ≠ 0) :
    0 < φ b := by
  obtain ⟨r, hr1, hle⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := 1) hb
  have h1 : (1 : ℝ) ≤ (r : ℝ) * φ b := by
    simpa [φ.map_mul, φ.map_natCast] using φ.apply_mono hle
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_contra hnp
  have hle0 : φ b ≤ 0 := not_lt.mp hnp
  have : (r : ℝ) * φ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le hle0
  linarith

@[simp]
theorem apply_eq_zero_iff [IsStrassenPreorder S] (φ : SpectralPoint S) {a : S} :
    φ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ (φ.apply_pos_of_ne_zero hne).ne' h, fun h ↦ h ▸ φ.map_zero⟩

end SpectralPoint

namespace StrassenPreorder

variable {S : Type u} [CommSemiring S] [Preorder S]

section Basic

variable [IsStrassenPreorder S]

theorem natCast_le_natCast {r s : ℕ} (h : r ≤ s) : (r : S) ≤ (s : S) :=
  (IsStrassenPreorder.natCast_le_natCast_iff r s).mpr h

theorem one_ne_zero_in_strassen : (1 : S) ≠ 0 := by
  intro h10
  have hle : ((1 : ℕ) : S) ≤ ((0 : ℕ) : S) := by simp [h10]
  have := (IsStrassenPreorder.natCast_le_natCast_iff (S := S) 1 0).mp hle
  omega

scoped instance instNontrivial : Nontrivial S :=
  ⟨⟨1, 0, one_ne_zero_in_strassen⟩⟩

/-- Every element in a Strassen preordered semiring is bounded below by `0`. -/
theorem zero_le (x : S) : (0 : S) ≤ x := by
  have h01 : (0 : S) ≤ (1 : S) := by
    simpa using natCast_le_natCast (S := S) (Nat.zero_le 1)
  simpa using IsStrassenPreorder.mul_le_mul_right (0 : S) (1 : S) h01 x

theorem add_le_add_left {a b : S} (hab : a ≤ b) (c : S) : c + a ≤ c + b := by
  simpa [add_comm] using IsStrassenPreorder.add_le_add_right a b hab c

theorem add_le_add {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  (IsStrassenPreorder.add_le_add_right a b hab c).trans (add_le_add_left hcd b)

theorem mul_le_mul_left {a b : S} (hab : a ≤ b) (c : S) : c * a ≤ c * b := by
  simpa [mul_comm] using IsStrassenPreorder.mul_le_mul_right a b hab c

theorem mul_le_mul {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (IsStrassenPreorder.mul_le_mul_right a b hab c).trans (mul_le_mul_left hcd b)

theorem pow_le_pow_left {a b : S} (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih hab

theorem sum_le_sum {ι : Type*} {s : Finset ι} {f g : ι → S} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_le_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem single_le_sum {ι : Type*} (s : Finset ι) (f : ι → S) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  have h0 : (0 : S) ≤ ∑ j ∈ s.erase i, f j := by
    simpa using sum_le_sum (s := s.erase i) (f := fun _ ↦ (0 : S)) (g := f)
      (fun j _ ↦ zero_le (f j))
  simpa using add_le_add_left h0 (f i)

/-- **Multiplicative catalyst cancellation**: if `1 ≤ z` and `z * x ≤ z * y`, then
`x ^ L ≤ z * y ^ L` for every `L : ℕ`. -/
theorem catalyst_cancel {z x y : S} (hz : (1 : S) ≤ z) (hxy : z * x ≤ z * y) (L : ℕ) :
    x ^ L ≤ z * y ^ L := by
  have hpow : ∀ n : ℕ, z * x ^ n ≤ z * y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc z * x ^ (n + 1) = (z * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (z * y ^ n) * x := IsStrassenPreorder.mul_le_mul_right _ _ ih x
        _ = (z * x) * y ^ n := by ring
        _ ≤ (z * y) * y ^ n := IsStrassenPreorder.mul_le_mul_right _ _ hxy (y ^ n)
        _ = z * y ^ (n + 1) := by rw [pow_succ]; ring
  calc x ^ L = 1 * x ^ L := (one_mul _).symm
    _ ≤ z * x ^ L := IsStrassenPreorder.mul_le_mul_right 1 z hz (x ^ L)
    _ ≤ z * y ^ L := hpow L

/-! ### Abstract Rank, Asymptotic Rank, and Asymptotic Restriction -/

theorem exists_le_natCast (a : S) : ∃ r : ℕ, a ≤ (r : S) := by
  obtain ⟨r, _, hr⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := a) one_ne_zero_in_strassen
  exact ⟨r, by simpa using hr⟩

/-- The *abstract rank* of `a : S`: the least natural number `r` such that `a ≤ (r : S)`. -/
noncomputable def abstractRank (a : S) : ℕ :=
  sInf {r : ℕ | a ≤ (r : S)}

theorem le_natCast_abstractRank (a : S) : a ≤ (abstractRank a : S) :=
  let ⟨r, hr⟩ := exists_le_natCast a
  Nat.sInf_mem (s := {r : ℕ | a ≤ (r : S)}) ⟨r, hr⟩

theorem abstractRank_le_iff {a : S} {r : ℕ} : abstractRank a ≤ r ↔ a ≤ (r : S) :=
  ⟨fun h ↦ (le_natCast_abstractRank a).trans (natCast_le_natCast h),
    fun h ↦ Nat.sInf_le h⟩

@[simp]
theorem abstractRank_zero : abstractRank (0 : S) = 0 :=
  Nat.eq_zero_of_le_zero (abstractRank_le_iff.mpr (by simp))

@[simp]
theorem abstractRank_natCast (r : ℕ) : abstractRank (r : S) = r :=
  le_antisymm (abstractRank_le_iff.mpr le_rfl)
    ((IsStrassenPreorder.natCast_le_natCast_iff r _).mp (le_natCast_abstractRank (r : S)))

theorem abstractRank_mono {a b : S} (hab : a ≤ b) : abstractRank a ≤ abstractRank b :=
  abstractRank_le_iff.mpr (hab.trans (le_natCast_abstractRank b))

theorem abstractRank_add_le (a b : S) :
    abstractRank (a + b) ≤ abstractRank a + abstractRank b := by
  rw [abstractRank_le_iff, Nat.cast_add]
  exact add_le_add (le_natCast_abstractRank a) (le_natCast_abstractRank b)

theorem abstractRank_mul_le (a b : S) :
    abstractRank (a * b) ≤ abstractRank a * abstractRank b := by
  rw [abstractRank_le_iff, Nat.cast_mul]
  exact mul_le_mul (le_natCast_abstractRank a) (le_natCast_abstractRank b)

theorem submultiplicative_abstractRank_pow (a : S) :
    Submultiplicative (fun n : ℕ ↦ (abstractRank (a ^ n) : ℝ)) := by
  intro m n
  dsimp only
  rw [pow_add, ← Nat.cast_mul]
  exact_mod_cast abstractRank_mul_le (a ^ m) (a ^ n)

/-- The *asymptotic rank* of `a : S`, defined as the Fekete limit
`inf_{n ≥ 1} abstractRank (a ^ n) ^ (1 / n)`. -/
noncomputable def asymptoticRank (a : S) : ℝ :=
  (submultiplicative_abstractRank_pow a).lim

/-- **Fekete convergence for asymptotic rank**: `abstractRank (a ^ n) ^ (1 / n)` converges to
`asymptoticRank a` as `n → ∞`. -/
theorem tendsto_asymptoticRank (a : S) :
    Filter.Tendsto (fun n : ℕ ↦ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds (asymptoticRank a)) :=
  (submultiplicative_abstractRank_pow a).tendsto_lim fun _ ↦ Nat.cast_nonneg _

theorem asymptoticRank_le_rpow (a : S) {n : ℕ} (hn : n ≠ 0) :
    asymptoticRank a ≤ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_abstractRank_pow a).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hn

theorem asymptoticRank_nonneg (a : S) : 0 ≤ asymptoticRank a :=
  ge_of_tendsto (tendsto_asymptoticRank a) <| Filter.Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _

@[simp]
theorem asymptoticRank_zero : asymptoticRank (0 : S) = 0 := by
  refine le_antisymm ?_ (asymptoticRank_nonneg 0)
  simpa using asymptoticRank_le_rpow (0 : S) one_ne_zero

theorem spectralPoint_le_abstractRank (φ : SpectralPoint S) (a : S) :
    φ a ≤ (abstractRank a : ℝ) := by
  simpa using φ.apply_mono (le_natCast_abstractRank a)

theorem spectralPoint_le_asymptoticRank (φ : SpectralPoint S) (a : S) :
    φ a ≤ asymptoticRank a := by
  unfold asymptoticRank Submultiplicative.lim
  refine le_csInf
    ⟨(abstractRank (a ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : 0 < n := Set.mem_Ici.mp hn
  have hpow : (φ a) ^ n ≤ (abstractRank (a ^ n) : ℝ) := by
    rw [← φ.map_pow]
    exact spectralPoint_le_abstractRank φ (a ^ n)
  calc φ a = ((φ a) ^ n) ^ (n : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (φ.apply_nonneg a) hn_pos.ne').symm
    _ ≤ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (φ.apply_nonneg a) n) hpow (by positivity)

/-- Compactness of `SpectralPoint S` in the pointwise convergence topology. -/
instance compactSpace_spectralPoint : CompactSpace (SpectralPoint S) := by
  let box : Set (S → ℝ) := Set.pi Set.univ fun a : S ↦ Set.Icc 0 (abstractRank a : ℝ)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : Set (S → ℝ) :=
    box ∩ ({f | f 0 = 0} ∩ ({f | f 1 = 1} ∩
      ((⋂ (a : S) (b : S), {f | f (a + b) = f a + f b}) ∩
       ((⋂ (a : S) (b : S), {f | f (a * b) = f a * f b}) ∩
        (⋂ (a : S) (b : S) (_ : a ≤ b), {f | f a ≤ f b})))))
  have hclosed_rhs :
      IsClosed ({f : S → ℝ | f 0 = 0} ∩ ({f | f 1 = 1} ∩
        ((⋂ (a : S) (b : S), {f | f (a + b) = f a + f b}) ∩
         ((⋂ (a : S) (b : S), {f | f (a * b) = f a * f b}) ∩
          (⋂ (a : S) (b : S) (_ : a ≤ b), {f | f a ≤ f b}))))) := by
    refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
    refine IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b))) ?_
    refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))) ?_
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply a) (continuous_apply b)
  have hK_compact : IsCompact K := hbox_compact.inter_right hclosed_rhs
  have hrange : Set.range (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) = K := by
    ext f
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨fun a _ ↦ ⟨φ.apply_nonneg a, spectralPoint_le_abstractRank φ a⟩,
        φ.map_zero, φ.map_one, ?_, ?_, ?_⟩
      · exact Set.mem_iInter₂.mpr fun a b ↦ φ.map_add a b
      · exact Set.mem_iInter₂.mpr fun a b ↦ φ.map_mul a b
      · exact Set.mem_iInter₂.mpr fun a b ↦ Set.mem_iInter.mpr fun hab ↦ φ.apply_mono hab
    · rintro ⟨hbox, hf0, hf1, hadd, hmul, hmono⟩
      refine ⟨⟨f, fun a ↦ (hbox a (Set.mem_univ a)).1, hf0, hf1,
        fun a b ↦ Set.mem_iInter₂.mp hadd a b,
        fun a b ↦ Set.mem_iInter₂.mp hmul a b,
        fun a b hab ↦ Set.mem_iInter.mp (Set.mem_iInter₂.mp hmono a b) hab⟩, rfl⟩
  have hind : Topology.IsInducing (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) := ⟨rfl⟩
  rw [← isCompact_univ_iff]
  rw [hind.isCompact_iff, Set.image_univ, hrange]
  exact hK_compact

end Basic

/-- **Asymptotic restriction** (`a ≲ b`): there exist positive integers `h n` (`n ≥ 1`) with
`log (h n) / n → 0` such that `a ^ n ≤ (h n : S) * b ^ n` for all sufficiently large `n`. -/
@[expose] def AsymptoticLe (a b : S) : Prop :=
  ∃ h : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ h n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (h n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ᶠ n in Filter.atTop, a ^ n ≤ (h n : S) * b ^ n

theorem AsymptoticLe.refl (a : S) : AsymptoticLe a a :=
  ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, by simp, Filter.Eventually.of_forall fun _ ↦ by simp⟩

theorem AsymptoticLe.of_le [IsStrassenPreorder S] {a b : S} (hab : a ≤ b) : AsymptoticLe a b :=
  ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, by simp,
    Filter.Eventually.of_forall fun n ↦ by simpa using pow_le_pow_left hab n⟩

theorem AsymptoticLe.trans [IsStrassenPreorder S] {a b c : S}
    (hab : AsymptoticLe a b) (hbc : AsymptoticLe b c) : AsymptoticLe a c := by
  obtain ⟨h₁, hh₁, hlog₁, hev₁⟩ := hab
  obtain ⟨h₂, hh₂, hlog₂, hev₂⟩ := hbc
  refine ⟨fun n ↦ h₁ n * h₂ n, fun n hn ↦ Nat.mul_le_mul (hh₁ n hn) (hh₂ n hn), ?_, ?_⟩
  · have hcongr : (fun n : ℕ ↦ Real.log ((h₁ n * h₂ n : ℕ) : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ Real.log (h₁ n : ℝ) / (n : ℝ) + Real.log (h₂ n : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have p1 : (0 : ℝ) < (h₁ n : ℝ) := by exact_mod_cast hh₁ n hn
      have p2 : (0 : ℝ) < (h₂ n : ℝ) := by exact_mod_cast hh₂ n hn
      rw [Nat.cast_mul, Real.log_mul p1.ne' p2.ne', add_div]
    simpa using (hlog₁.add hlog₂).congr' hcongr.symm
  · filter_upwards [hev₁, hev₂] with n hn₁ hn₂
    calc a ^ n ≤ (h₁ n : S) * b ^ n := hn₁
      _ ≤ (h₁ n : S) * ((h₂ n : S) * c ^ n) := mul_le_mul_left hn₂ _
      _ = ((h₁ n * h₂ n : ℕ) : S) * c ^ n := by rw [Nat.cast_mul, mul_assoc]

theorem AsymptoticLe.spectralPoint_le [IsStrassenPreorder S] {a b : S} (hab : AsymptoticLe a b)
    (φ : SpectralPoint S) : φ a ≤ φ b := by
  obtain ⟨h, hh1, hlog, hev⟩ := hab
  by_cases hb0 : φ b = 0
  · have hb_zero : b = 0 := (φ.apply_eq_zero_iff).mp hb0
    subst hb_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hm := hN (max N 1) (le_max_left N 1)
    have hm_pos : 1 ≤ max N 1 := le_max_right N 1
    rw [zero_pow (by omega), mul_zero] at hm
    have hφ0 : (φ a) ^ (max N 1) ≤ 0 := by
      simpa [φ.map_pow] using φ.apply_mono hm
    have hpow0 : (φ a) ^ (max N 1) = 0 :=
      le_antisymm hφ0 (pow_nonneg (φ.apply_nonneg a) _)
    rw [hb0, eq_zero_of_pow_eq_zero hpow0]
  · have hb_pos : 0 < φ b := lt_of_le_of_ne (φ.apply_nonneg b) (Ne.symm hb0)
    by_cases ha0 : φ a = 0
    · rw [ha0]; exact hb_pos.le
    · have ha_pos : 0 < φ a := lt_of_le_of_ne (φ.apply_nonneg a) (Ne.symm ha0)
      have hdiff : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log (φ a) - Real.log (φ b) ≤ Real.log (h n : ℝ) / (n : ℝ) := by
        filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hh_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh1 n hn1)
        have hφn : (φ a) ^ n ≤ (h n : ℝ) * (φ b) ^ n := by
          simpa [φ.map_pow, φ.map_mul, φ.map_natCast] using φ.apply_mono hn
        have hlog_le := Real.log_le_log (pow_pos ha_pos n) hφn
        rw [Real.log_pow, Real.log_mul hh_pos.ne' (pow_pos hb_pos n).ne', Real.log_pow] at hlog_le
        rw [le_div_iff₀ hnR]
        linarith
      have hle0 : Real.log (φ a) - Real.log (φ b) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlog hdiff
      exact (Real.log_le_log_iff ha_pos hb_pos).mp (by linarith)

/-! ### Covering Monoid Gauge Proof of Strassen's Spectral Duality -/

section DualityProof

variable [IsStrassenPreorder S]

private def semiringCovering : Cslib.Covering S where
  CoveredBy {κ} _ t b := t ≤ ∑ k : κ, b k
  refl t := by simp
  bind {κ _ μ _ t b c} htb hbc := by
    refine htb.trans ((sum_le_sum fun k _ ↦ hbc k).trans ?_)
    rw [Fintype.sum_sigma]
  mul {κ _ t b} s htb := by
    calc t * s ≤ (∑ k : κ, b k) * s := IsStrassenPreorder.mul_le_mul_right _ _ htb s
      _ = ∑ k : κ, b k * s := Finset.sum_mul _ _ _

/-- Convert a multiplicative upper functional `F : S → ℝ` respecting `(1, 2, 1/2)` into an
element of `SpectralPoint S`. -/
private theorem spectralPoint_of_upperFunctional {F : S → ℝ}
    (hF : Cslib.Covering.IsUpperFunctional (semiringCovering (S := S)) F)
    (hmul : ∀ s t, F (s * t) = F s * F t)
    (h12 : Cslib.Covering.Respects F 1 (2 : S) (1 / 2 : ℝ)) :
    ∃ φ : SpectralPoint S, ∀ t, φ t = F t := by
  have hmono : Monotone F := fun a b hab ↦ by
    have hcov : (semiringCovering (S := S)).CoveredBy a (fun _ : Unit ↦ b) := by
      simpa [semiringCovering]
    simpa using hF.le_sum a (fun _ : Unit ↦ b) hcov
  have hsubadd : ∀ a b, F (a + b) ≤ F a + F b := fun a b ↦ by
    have hcov : (semiringCovering (S := S)).CoveredBy (a + b)
        (fun i : Bool ↦ if i then a else b) := by
      simp [semiringCovering]
    have hle := hF.le_sum (a + b) (fun i : Bool ↦ if i then a else b) hcov
    simpa [Fintype.sum_bool, add_comm] using hle
  have hF2 : F 2 = 2 := by
    have hle2 : F 2 ≤ 2 := by
      have := hsubadd 1 1
      norm_num [hF.map_one] at this
      simpa [one_add_one_eq_two] using this
    have hge2 : 2 ≤ F 2 := by
      have := h12 1
      rw [mul_one, one_mul, hF.map_one] at this
      linarith
    linarith
  have hF0 : F 0 = 0 := by
    have h02 : F (0 * 2) = F 0 * F 2 := hmul 0 2
    rw [zero_mul, hF2] at h02
    linarith
  have hF_nat_le : ∀ n : ℕ, F (n : S) ≤ (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [hF0]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (hsubadd (n : S) 1).trans (by linarith [hF.map_one])
  have hF_two_pow : ∀ m : ℕ, F ((2 : S) ^ m) = (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [hF.map_one]
    | succ m ih => rw [pow_succ, hmul, ih, hF2, pow_succ]
  have hF_nat : ∀ n : ℕ, F (n : S) = (n : ℝ) := by
    intro n
    refine le_antisymm (hF_nat_le n) ?_
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have heq : ((2 ^ n : ℕ) : S) = (n : S) + ((2 ^ n - n : ℕ) : S) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
    have hpow_cast : ((2 ^ n : ℕ) : S) = (2 : S) ^ n := by simp
    have hsum_le := hsubadd (n : S) ((2 ^ n - n : ℕ) : S)
    rw [← heq, hpow_cast, hF_two_pow n] at hsum_le
    have hrem := hF_nat_le (2 ^ n - n)
    have hcast_sub : ((2 ^ n - n : ℕ) : ℝ) = (2 : ℝ) ^ n - (n : ℝ) := by
      rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    refine le_antisymm (hsubadd a b) ?_
    have hpow_bound : ∀ N : ℕ, (F a + F b) ^ N ≤ ((N + 1 : ℕ) : ℝ) * (F (a + b)) ^ N := by
      intro N
      have hterm : ∀ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * (F a) ^ k * (F b) ^ (N - k) ≤ (F (a + b)) ^ N := by
        intro k hk
        have hsingle : (N.choose k : S) * a ^ k * b ^ (N - k) ≤ (a + b) ^ N := by
          rw [Commute.add_pow (Commute.all a b) N]
          have hle := single_le_sum (Finset.range (N + 1))
            (fun j ↦ a ^ j * b ^ (N - j) * (N.choose j : S)) hk
          simpa [mul_comm, mul_left_comm, mul_assoc] using hle
        have hpowF : ∀ (x : S) (m : ℕ), F (x ^ m) = (F x) ^ m := fun x m ↦ by
          induction m with
          | zero => simp [hF.map_one]
          | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
        have hFk : F ((N.choose k : S) * a ^ k * b ^ (N - k)) =
            (N.choose k : ℝ) * (F a) ^ k * (F b) ^ (N - k) := by
          rw [hmul, hmul, hF_nat, hpowF, hpowF]
        rw [← hFk, ← hpowF (a + b) N]
        exact hmono hsingle
      calc (F a + F b) ^ N
          = ∑ k ∈ Finset.range (N + 1), (F a) ^ k * (F b) ^ (N - k) * (N.choose k : ℝ) :=
            add_pow (F a) (F b) N
        _ = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (F a) ^ k * (F b) ^ (N - k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ _ ∈ Finset.range (N + 1), (F (a + b)) ^ N := Finset.sum_le_sum hterm
        _ = ((N + 1 : ℕ) : ℝ) * (F (a + b)) ^ N := by simp
    by_cases h0 : F (a + b) = 0
    · have h1 := hpow_bound 1
      simp [h0] at h1
      linarith [hF.nonneg a, hF.nonneg b]
    · have hpos : 0 < F (a + b) := lt_of_le_of_ne (hF.nonneg _) (Ne.symm h0)
      by_contra hlt
      push Not at hlt
      set δ : ℝ := (F a + F b) / F (a + b) - 1
      have hδ : 0 < δ := by
        dsimp [δ]
        have : 1 < (F a + F b) / F (a + b) := (one_lt_div hpos).mpr hlt
        linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2 + 2)
      have hN2 : 2 ≤ N := by
        have : (0 : ℝ) < 2 / δ ^ 2 := by positivity
        have : (2 : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast this.le
      have hbinom : (1 : ℝ) + ((N.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ N := by
        have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (N + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        calc (1 : ℝ) + ((N.choose 2 : ℕ) : ℝ) * δ ^ 2
            = ∑ k ∈ ({0, 2} : Finset ℕ), δ ^ k * (1 : ℝ) ^ (N - k) * (N.choose k : ℝ) := by
              rw [Finset.sum_pair (by decide)]
              simp [mul_comm]
          _ ≤ ∑ k ∈ Finset.range (N + 1), δ ^ k * (1 : ℝ) ^ (N - k) * (N.choose k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = (1 + δ) ^ N := by rw [add_comm (1 : ℝ) δ, add_pow]
      have hchoose2 : ((N : ℝ) * ((N : ℝ) - 1)) / 2 = ((N.choose 2 : ℕ) : ℝ) := by
        rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self N).two_dvd (by norm_num)]
        simp [Nat.cast_sub (by omega : 1 ≤ N)]
      have hgt : ((N + 1 : ℕ) : ℝ) < (1 + δ) ^ N := by
        have hN_sub : 2 / δ ^ 2 + 1 < (N : ℝ) - 1 := by linarith
        have hprod : 2 * (N : ℝ) < (N : ℝ) * ((N : ℝ) - 1) * δ ^ 2 := by
          have h1 : 2 < ((N : ℝ) - 1) * δ ^ 2 := by
            rw [← div_lt_iff₀ (sq_pos_of_pos hδ)]
            linarith
          have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
          calc 2 * (N : ℝ) = (N : ℝ) * 2 := mul_comm _ _
            _ < (N : ℝ) * (((N : ℝ) - 1) * δ ^ 2) := mul_lt_mul_of_pos_left h1 hN_pos
            _ = (N : ℝ) * ((N : ℝ) - 1) * δ ^ 2 := by ring
        have hgt2 : (N : ℝ) < ((N.choose 2 : ℕ) : ℝ) * δ ^ 2 := by
          rw [← hchoose2]
          linarith
        push_cast
        linarith
      have h1d : 1 + δ = (F a + F b) / F (a + b) := by dsimp [δ]; ring
      rw [h1d, div_pow, lt_div_iff₀ (pow_pos hpos N)] at hgt
      linarith [hpow_bound N]
  exact ⟨⟨F, hF.nonneg, hF0, hF.map_one, hadd, hmul, hmono⟩, fun _ ↦ rfl⟩

/-- A dyadic covering certificate for `t` relative to `(C, A, η)` at level `(m, k)` and weight `W`:
`(2^m : S) * t * C^k ≤ ∑_{i < n} C^(u i) * A^(v i)` with `u i + v i = k` and
`∑_{i < n} η^(v i) ≤ 2^m * W`. -/
private structure DyadicCert (C A : S) (η : ℝ) (t : S) (m k : ℕ) (W : ℝ) where
  len : ℕ
  u : Fin len → ℕ
  v : Fin len → ℕ
  uv_eq : ∀ i, u i + v i = k
  le_sum : ((2 ^ m : ℕ) : S) * t * C ^ k ≤ ∑ i : Fin len, C ^ (u i) * A ^ (v i)
  weight_le : ∑ i : Fin len, η ^ (v i) ≤ (2 : ℝ) ^ m * W

private def certWeightSet (C A : S) (η : ℝ) (t : S) : Set ℝ :=
  {W : ℝ | 0 ≤ W ∧ ∃ m k : ℕ, Nonempty (DyadicCert C A η t m k W)}

private theorem dyadicCert_shift_m {C A t : S} {η W : ℝ} {m k : ℕ}
    (cert : DyadicCert C A η t m k W) (d : ℕ) :
    Nonempty (DyadicCert C A η t (m + d) k W) := by
  induction d with
  | zero => exact ⟨cert⟩
  | succ d ih =>
    obtain ⟨c⟩ := ih
    refine ⟨{
      len := c.len + c.len
      u := Fin.append c.u c.u
      v := Fin.append c.v c.v
      uv_eq := fun i ↦ by
        rcases h : finSumFinEquiv.symm i with j | j
        · have hi : i = Fin.castAdd c.len j := by simpa using congrArg finSumFinEquiv h
          rw [hi, Fin.append_left, Fin.append_left, c.uv_eq j]
        · have hi : i = Fin.natAdd c.len j := by simpa using congrArg finSumFinEquiv h
          rw [hi, Fin.append_right, Fin.append_right, c.uv_eq j]
      le_sum := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        calc ((2 ^ (m + (d + 1)) : ℕ) : S) * t * C ^ k
            = ((2 ^ (m + d) : ℕ) : S) * t * C ^ k + ((2 ^ (m + d) : ℕ) : S) * t * C ^ k := by
              rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
              ring
          _ ≤ (∑ i : Fin c.len, C ^ c.u i * A ^ c.v i) +
              (∑ i : Fin c.len, C ^ c.u i * A ^ c.v i) := add_le_add c.le_sum c.le_sum
      weight_le := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        have := c.weight_le
        rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ]
        linarith
    }⟩

private theorem dyadicCert_shift_k {C A t : S} {η W : ℝ} {m k : ℕ}
    (cert : DyadicCert C A η t m k W) (d : ℕ) :
    Nonempty (DyadicCert C A η t m (k + d) W) :=
  ⟨⟨cert.len, fun i ↦ cert.u i + d, cert.v, fun i ↦ by have := cert.uv_eq i; omega, by
      calc ((2 ^ m : ℕ) : S) * t * C ^ (k + d)
          = (((2 ^ m : ℕ) : S) * t * C ^ k) * C ^ d := by rw [pow_add]; ring
        _ ≤ (∑ i : Fin cert.len, C ^ cert.u i * A ^ cert.v i) * C ^ d :=
          IsStrassenPreorder.mul_le_mul_right _ _ cert.le_sum (C ^ d)
        _ = ∑ i : Fin cert.len, C ^ (cert.u i + d) * A ^ cert.v i := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring,
    cert.weight_le⟩⟩

private theorem certWeightSet_nonempty (C A : S) (η : ℝ) (t : S) :
    (certWeightSet C A η t).Nonempty := by
  obtain ⟨q, hq⟩ := exists_le_natCast t
  exact ⟨(q : ℝ), Nat.cast_nonneg q, 0, 0,
    ⟨⟨q, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ rfl, by simpa using hq, by simp⟩⟩⟩

omit [IsStrassenPreorder S] in
private theorem one_mem_certWeightSet (C A : S) (η : ℝ) :
    (1 : ℝ) ∈ certWeightSet C A η 1 :=
  ⟨zero_le_one, 0, 0, ⟨⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ rfl, by simp, by simp⟩⟩⟩

private theorem mul_mem_certWeightSet (C A : S) {η : ℝ} (hη : 0 < η) (s t : S)
    {Ws Wt : ℝ} (hs : Ws ∈ certWeightSet C A η s) (ht : Wt ∈ certWeightSet C A η t) :
    Ws * Wt ∈ certWeightSet C A η (s * t) := by
  obtain ⟨hWs, ms, ks, ⟨cs⟩⟩ := hs
  obtain ⟨hWt, mt', kt, ⟨ct⟩⟩ := ht
  let e : Fin (cs.len * ct.len) ≃ Fin cs.len × Fin ct.len := finProdFinEquiv.symm
  refine ⟨mul_nonneg hWs hWt, ms + mt', ks + kt, ⟨{
    len := cs.len * ct.len
    u := fun p ↦ cs.u (e p).1 + ct.u (e p).2
    v := fun p ↦ cs.v (e p).1 + ct.v (e p).2
    uv_eq := fun p ↦ by have := cs.uv_eq (e p).1; have := ct.uv_eq (e p).2; omega
    le_sum := by
      calc ((2 ^ (ms + mt') : ℕ) : S) * (s * t) * C ^ (ks + kt)
          = (((2 ^ ms : ℕ) : S) * s * C ^ ks) * (((2 ^ mt' : ℕ) : S) * t * C ^ kt) := by
            rw [pow_add, pow_add, Nat.cast_mul]; ring
        _ ≤ (∑ i : Fin cs.len, C ^ cs.u i * A ^ cs.v i) *
            (∑ j : Fin ct.len, C ^ ct.u j * A ^ ct.v j) := mul_le_mul cs.le_sum ct.le_sum
        _ = ∑ p : Fin cs.len × Fin ct.len,
            C ^ (cs.u p.1 + ct.u p.2) * A ^ (cs.v p.1 + ct.v p.2) := by
            rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [pow_add, pow_add]; ring
        _ = ∑ p : Fin (cs.len * ct.len),
            C ^ (cs.u (e p).1 + ct.u (e p).2) * A ^ (cs.v (e p).1 + ct.v (e p).2) :=
            (Equiv.sum_comp e _).symm
    weight_le := by
      have hsum_eq : ∑ p : Fin (cs.len * ct.len), η ^ (cs.v (e p).1 + ct.v (e p).2) =
          (∑ i : Fin cs.len, η ^ cs.v i) * (∑ j : Fin ct.len, η ^ ct.v j) := by
        have hcomp := Equiv.sum_comp e (fun q : Fin cs.len × Fin ct.len ↦ η ^ (cs.v q.1 + ct.v q.2))
        rw [hcomp, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pow_add η _ _
      rw [hsum_eq, pow_add]
      calc (∑ i : Fin cs.len, η ^ cs.v i) * (∑ j : Fin ct.len, η ^ ct.v j)
          ≤ ((2 : ℝ) ^ ms * Ws) * ((2 : ℝ) ^ mt' * Wt) :=
            _root_.mul_le_mul cs.weight_le ct.weight_le
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 : ℝ) ^ ms * (2 : ℝ) ^ mt' * (Ws * Wt) := by ring
  }⟩⟩

private theorem sum_mem_certWeightSet (C A : S) (η : ℝ) {κ : Type} [Fintype κ]
    (t : S) (b : κ → S) (hb : (semiringCovering (S := S)).CoveredBy t b)
    (w : κ → ℝ) (hw : ∀ i, w i ∈ certWeightSet C A η (b i)) :
    ∃ w' ∈ certWeightSet C A η t, w' ≤ ∑ i : κ, w i := by
  classical
  choose hw0 m k hc using hw
  let M : ℕ := Finset.univ.sup m
  let K : ℕ := Finset.univ.sup k
  have halign : ∀ i : κ, Nonempty (DyadicCert C A η (b i) M K (w i)) := fun i ↦ by
    have hm : m i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have hk : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨c1⟩ := dyadicCert_shift_m (hc i).some (M - m i)
    rw [Nat.add_sub_of_le hm] at c1
    obtain ⟨c2⟩ := dyadicCert_shift_k c1 (K - k i)
    rw [Nat.add_sub_of_le hk] at c2
    exact ⟨c2⟩
  let calign : ∀ i : κ, DyadicCert C A η (b i) M K (w i) := fun i ↦ Classical.choice (halign i)
  let idxEquiv : (Σ i : κ, Fin (calign i).len) ≃
      Fin (Fintype.card (Σ i : κ, Fin (calign i).len)) :=
    Fintype.equivFin _
  refine ⟨∑ i : κ, w i, ⟨Finset.sum_nonneg fun i _ ↦ hw0 i, M, K, ⟨{
    len := Fintype.card (Σ i : κ, Fin (calign i).len)
    u := fun p ↦ (calign (idxEquiv.symm p).1).u (idxEquiv.symm p).2
    v := fun p ↦ (calign (idxEquiv.symm p).1).v (idxEquiv.symm p).2
    uv_eq := fun p ↦ (calign (idxEquiv.symm p).1).uv_eq (idxEquiv.symm p).2
    le_sum := by
      calc ((2 ^ M : ℕ) : S) * t * C ^ K
          = t * (((2 ^ M : ℕ) : S) * C ^ K) := by ring
        _ ≤ (∑ i : κ, b i) * (((2 ^ M : ℕ) : S) * C ^ K) :=
            IsStrassenPreorder.mul_le_mul_right _ _ hb _
        _ = ∑ i : κ, ((2 ^ M : ℕ) : S) * b i * C ^ K := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : κ, ∑ j : Fin (calign i).len,
            C ^ (calign i).u j * A ^ (calign i).v j :=
            sum_le_sum fun i _ ↦ (calign i).le_sum
        _ = ∑ x : Σ i : κ, Fin (calign i).len,
            C ^ (calign x.1).u x.2 * A ^ (calign x.1).v x.2 :=
            (Fintype.sum_sigma
              (f := fun x : Σ i : κ, Fin (calign i).len ↦
                C ^ (calign x.1).u x.2 * A ^ (calign x.1).v x.2)).symm
        _ = _ := (Equiv.sum_comp idxEquiv.symm
            (fun x : Σ i : κ,
              Fin (calign i).len ↦ C ^ (calign x.1).u x.2 * A ^ (calign x.1).v x.2)).symm
    weight_le := by
      have hcomp := Equiv.sum_comp idxEquiv.symm
        (fun x : Σ i : κ, Fin (calign i).len ↦ η ^ (calign x.1).v x.2)
      rw [hcomp, Fintype.sum_sigma
        (f := fun x : Σ i : κ, Fin (calign i).len ↦ η ^ (calign x.1).v x.2), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (calign i).weight_le
  }⟩⟩, le_rfl⟩

/-- **Case A of Strassen Spectral Duality**: if `1` has no dyadic certificate of weight `< 1`,
then there exists `φ : SpectralPoint S` satisfying `φ A ≤ η * φ C`. -/
private theorem exists_spectralPoint_of_no_lt_one_cert (C A : S) {η : ℝ} (hη : 0 < η)
    (hno : ∀ W ∈ certWeightSet C A η 1, 1 ≤ W) :
    ∃ φ : SpectralPoint S, φ A ≤ η * φ C := by
  have hp0 : Cslib.Covering.IsUpperFunctional (semiringCovering (S := S))
      (fun t ↦ sInf (certWeightSet C A η t)) :=
    Cslib.Covering.isUpperFunctional_sInf
      (certWeightSet_nonempty C A η)
      (fun _ _ hw ↦ hw.1)
      (one_mem_certWeightSet C A η)
      hno
      (fun s t Ws hs Wt ht ↦ mul_mem_certWeightSet C A hη s t hs ht)
      (sum_mem_certWeightSet C A η)
  have hrespAC : Cslib.Covering.Respects (fun t ↦ sInf (certWeightSet C A η t)) A C η := by
    refine Cslib.Covering.respects_sInf (certWeightSet_nonempty C A η) (fun _ _ hw ↦ hw.1) hη ?_
    intro t W ⟨hW0, m, k, ⟨c⟩⟩
    refine ⟨mul_nonneg hη.le hW0, m, k + 1, ⟨{
      len := c.len
      u := c.u
      v := fun i ↦ c.v i + 1
      uv_eq := fun i ↦ by have := c.uv_eq i; omega
      le_sum := by
        calc ((2 ^ m : ℕ) : S) * (t * A) * C ^ (k + 1)
            = (((2 ^ m : ℕ) : S) * (t * C) * C ^ k) * A := by rw [pow_succ]; ring
          _ ≤ (∑ i : Fin c.len, C ^ c.u i * A ^ c.v i) * A :=
              IsStrassenPreorder.mul_le_mul_right _ _ c.le_sum A
          _ = ∑ i : Fin c.len, C ^ c.u i * A ^ (c.v i + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      weight_le := by
        have hsum : ∑ i : Fin c.len, η ^ (c.v i + 1) = η * ∑ i : Fin c.len, η ^ c.v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
        rw [hsum]
        calc η * ∑ i : Fin c.len, η ^ c.v i ≤ η * ((2 : ℝ) ^ m * W) :=
              mul_le_mul_of_nonneg_left c.weight_le hη.le
          _ = (2 : ℝ) ^ m * (η * W) := by ring
    }⟩⟩
  have hresp12 :
      Cslib.Covering.Respects (fun t ↦ sInf (certWeightSet C A η t)) 1 (2 : S) (1 / 2) := by
    refine Cslib.Covering.respects_sInf (certWeightSet_nonempty C A η) (fun _ _ hw ↦ hw.1)
      (by norm_num) ?_
    intro t W ⟨hW0, m, k, ⟨c⟩⟩
    refine ⟨by positivity, m + 1, k, ⟨{
      len := c.len
      u := c.u
      v := c.v
      uv_eq := c.uv_eq
      le_sum := by
        have heq : ((2 ^ (m + 1) : ℕ) : S) * (t * 1) * C ^ k =
            ((2 ^ m : ℕ) : S) * (t * 2) * C ^ k := by
          rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [heq]
        exact c.le_sum
      weight_le := by
        have := c.weight_le
        rw [pow_succ]
        linarith
    }⟩⟩
  obtain ⟨F, hF, hmul, _, hkeep⟩ := Cslib.Covering.IsUpperFunctional.exists_map_mul hp0
  obtain ⟨φ, hφ⟩ :=
    spectralPoint_of_upperFunctional hF hmul (hkeep 1 2 (1 / 2) (by norm_num) hresp12)
  refine ⟨φ, ?_⟩
  have h1 := hkeep A C η hη.le hrespAC 1
  simpa [hφ] using h1

/-- **Nonemptiness of the asymptotic spectrum**: every Strassen preordered commutative semiring
admits at least one spectral point. -/
theorem nonempty_spectralPoint : Nonempty (SpectralPoint S) := by
  obtain ⟨φ, -⟩ := exists_spectralPoint_of_no_lt_one_cert (1 : S) (0 : S)
    (η := (1 / 2 : ℝ)) (by norm_num) fun W ⟨_, m, k, ⟨c⟩⟩ ↦ by
      classical
      let S0 : Finset (Fin c.len) := Finset.univ.filter fun i ↦ c.v i = 0
      have hle_S : ((2 ^ m : ℕ) : S) ≤ (S0.card : S) := by
        have h1 := c.le_sum
        simp only [mul_one, one_mul, one_pow] at h1
        refine h1.trans (le_of_eq ?_)
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin c.len ↦ c.v i = 0)]
        have h0_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin c.len ↦ c.v i ≠ 0),
            (0 : S) ^ c.v i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ zero_pow (Finset.mem_filter.mp hi).2
        have h1_sum : ∑ i ∈ S0, (0 : S) ^ c.v i = (S0.card : S) := by
          have : ∀ i ∈ S0, (0 : S) ^ c.v i = 1 := fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2, pow_zero]
          rw [Finset.sum_congr rfl this]
          simp
        rw [h1_sum, h0_sum, add_zero]
      have hcard_ge : 2 ^ m ≤ S0.card :=
        (IsStrassenPreorder.natCast_le_natCast_iff _ _).mp hle_S
      have hsum_ge : (S0.card : ℝ) ≤ ∑ i : Fin c.len, (1 / 2 : ℝ) ^ c.v i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin c.len ↦ c.v i = 0)]
        have h1_sum : ∑ i ∈ S0, (1 / 2 : ℝ) ^ c.v i = (S0.card : ℝ) := by
          have : ∀ i ∈ S0, (1 / 2 : ℝ) ^ c.v i = 1 := fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2, pow_zero]
          rw [Finset.sum_congr rfl this]
          simp
        have h2_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin c.len ↦ c.v i ≠ 0),
            (1 / 2 : ℝ) ^ c.v i := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * W := by
        have hcast : (2 : ℝ) ^ m ≤ (S0.card : ℝ) := by exact_mod_cast hcard_ge
        linarith [c.weight_le]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      nlinarith
  exact ⟨φ⟩

private structure ReducedStepCert (C A : S) (η : ℝ) (M₁ k : ℕ) where
  len : ℕ
  u : Fin len → ℕ
  v : Fin len → ℕ
  uv_eq : ∀ i, u i + v i = k
  u_lt : ∀ i, u i < k
  le_sum : (M₁ : S) * C ^ k ≤ ∑ i : Fin len, C ^ u i * A ^ v i
  weight_le : ∑ i : Fin len, η ^ v i ≤ (M₁ : ℝ)

private structure PowerExpandCert (C A : S) (η : ℝ) (M₁ k N : ℕ) where
  len : ℕ
  r : Fin len → ℕ
  w : Fin len → ℕ
  rw_eq : ∀ i, r i + w i = N
  r_lt : ∀ i, r i < k
  le_sum : ((M₁ ^ N : ℕ) : S) * C ^ N ≤ ∑ i : Fin len, C ^ r i * A ^ w i
  weight_le : ∑ i : Fin len, η ^ w i ≤ (M₁ : ℝ) ^ N

private theorem powerExpandCert_scale {C A : S} {η : ℝ} {M₁ k N : ℕ}
    (cert : PowerExpandCert C A η M₁ k N) (L : ℕ) :
    ∃ (len' : ℕ) (r' w' : Fin len' → ℕ),
      (∀ i, r' i + w' i = N) ∧ (∀ i, r' i < k) ∧
      ((L * M₁ ^ N : ℕ) : S) * C ^ N ≤ ∑ i : Fin len', C ^ r' i * A ^ w' i ∧
      ∑ i : Fin len', η ^ w' i ≤ (L : ℝ) * (M₁ : ℝ) ^ N := by
  let e : Fin (L * cert.len) ≃ Fin L × Fin cert.len := finProdFinEquiv.symm
  refine ⟨L * cert.len, fun p ↦ cert.r (e p).2, fun p ↦ cert.w (e p).2,
    fun p ↦ cert.rw_eq (e p).2, fun p ↦ cert.r_lt (e p).2, ?_, ?_⟩
  · calc ((L * M₁ ^ N : ℕ) : S) * C ^ N
        = ∑ _ : Fin L, ((M₁ ^ N : ℕ) : S) * C ^ N := by
            simp [Nat.cast_mul, mul_assoc]
      _ ≤ ∑ _ : Fin L, ∑ j : Fin cert.len, C ^ cert.r j * A ^ cert.w j :=
            sum_le_sum fun _ _ ↦ cert.le_sum
      _ = ∑ p : Fin L × Fin cert.len, C ^ cert.r p.2 * A ^ cert.w p.2 := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
      _ = _ := (Equiv.sum_comp e
          (fun q : Fin L × Fin cert.len ↦ C ^ cert.r q.2 * A ^ cert.w q.2)).symm
  · have hcomp := Equiv.sum_comp e (fun q : Fin L × Fin cert.len ↦ η ^ cert.w q.2)
    rw [hcomp, ← Finset.univ_product_univ, Finset.sum_product]
    calc ∑ _ : Fin L, ∑ j : Fin cert.len, η ^ cert.w j
        ≤ ∑ _ : Fin L, (M₁ : ℝ) ^ N := Finset.sum_le_sum fun _ _ ↦ cert.weight_le
      _ = (L : ℝ) * (M₁ : ℝ) ^ N := by simp

/-- **Case B of Strassen Spectral Duality**: if `1` has a dyadic certificate of weight `W < 1`
with `0 < η < 1`, `A ≠ 0`, and `η⁻¹ < α`, then `C` is bounded along powers by `O(α ^ m)` copies
of `A ^ m`. -/
private theorem power_bound_of_lt_one_cert {C A : S} (hA : A ≠ 0) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) {W : ℝ} (hW : W ∈ certWeightSet C A η 1) (hW_lt : W < 1)
    {α : ℝ} (hα : η⁻¹ < α) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ K₀ * α ^ m ∧ C ^ m ≤ (h : S) * A ^ m := by
  obtain ⟨_, m₀, k₀, ⟨c0⟩⟩ := hW
  obtain ⟨c1⟩ := dyadicCert_shift_k c0 1
  set k : ℕ := k₀ + 1
  have hk_pos : 1 ≤ k := by omega
  classical
  let S0 : Finset (Fin c1.len) := Finset.univ.filter fun i ↦ c1.v i = 0
  let S1 : Finset (Fin c1.len) := Finset.univ.filter fun i ↦ c1.v i ≠ 0
  set R₀ : ℕ := S0.card
  set M₀ : ℕ := 2 ^ m₀
  have hM₀_cast : (M₀ : ℝ) = (2 : ℝ) ^ m₀ := by simp [M₀]
  have hsum_split_R : ∑ i : Fin c1.len, η ^ c1.v i =
      (R₀ : ℝ) + ∑ i ∈ S1, η ^ c1.v i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin c1.len ↦ c1.v i = 0)]
    congr 1
    have : ∀ i ∈ S0, η ^ c1.v i = 1 := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, pow_zero]
    rw [Finset.sum_congr rfl this]
    simp [R₀]
  have hS1_nonneg : 0 ≤ ∑ i ∈ S1, η ^ c1.v i := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR₀_lt : R₀ < M₀ := by
    have hlt_real : (R₀ : ℝ) < (M₀ : ℝ) := by
      have hw := c1.weight_le
      rw [hsum_split_R, ← hM₀_cast] at hw
      have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by dsimp [M₀]; positivity
      nlinarith
    exact_mod_cast hlt_real
  set D₀ : ℕ := M₀ - R₀
  have hD₀_pos : 1 ≤ D₀ := by omega
  let Y : S := ∑ i ∈ S1, C ^ c1.u i * A ^ c1.v i
  have hc1_split : (M₀ : S) * C ^ k ≤ (R₀ : S) * C ^ k + Y := by
    have h1 := c1.le_sum
    simp only [mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin c1.len ↦ c1.v i = 0)]
    congr 1
    have hS0_eq : ∀ i ∈ S0, C ^ c1.u i * A ^ c1.v i = C ^ k := fun i hi ↦ by
      have hv0 : c1.v i = 0 := (Finset.mem_filter.mp hi).2
      have huk : c1.u i = k := by have := c1.uv_eq i; omega
      rw [hv0, huk, pow_zero, mul_one]
    rw [Finset.sum_congr rfl hS0_eq]
    simp [R₀]
  have htelescope :
      ∀ T : ℕ, ((T * D₀ + R₀ : ℕ) : S) * C ^ k ≤ (R₀ : S) * C ^ k + (T : S) * Y := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hM₀_eq : D₀ + R₀ = M₀ := Nat.sub_add_cancel hR₀_lt.le
      calc (((T + 1) * D₀ + R₀ : ℕ) : S) * C ^ k
          = ((T * D₀ + R₀ : ℕ) : S) * C ^ k + (D₀ : S) * C ^ k := by
            push_cast; ring
        _ ≤ ((R₀ : S) * C ^ k + (T : S) * Y) + (D₀ : S) * C ^ k :=
            IsStrassenPreorder.add_le_add_right _ _ ih _
        _ = ((D₀ + R₀ : ℕ) : S) * C ^ k + (T : S) * Y := by push_cast; ring
        _ = (M₀ : S) * C ^ k + (T : S) * Y := by rw [hM₀_eq]
        _ ≤ ((R₀ : S) * C ^ k + Y) + (T : S) * Y :=
            IsStrassenPreorder.add_le_add_right _ _ hc1_split _
        _ = (R₀ : S) * C ^ k + ((T + 1 : ℕ) : S) * Y := by push_cast; ring
  obtain ⟨c, hc1, hCA⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := C) hA
  have hCr_le : ∀ r : ℕ, C ^ r ≤ ((c ^ r : ℕ) : S) * A ^ r := fun r ↦ by
    calc C ^ r ≤ ((c : S) * A) ^ r := pow_le_pow_left hCA r
      _ = ((c ^ r : ℕ) : S) * A ^ r := by rw [mul_pow, Nat.cast_pow]
  set δ : ℝ := (D₀ : ℝ) - ∑ i ∈ S1, η ^ c1.v i
  have hδ_pos : 0 < δ := by
    have hw := c1.weight_le
    rw [hsum_split_R, ← hM₀_cast] at hw
    have hD₀_real : (D₀ : ℝ) = (M₀ : ℝ) - (R₀ : ℝ) := Nat.cast_sub hR₀_lt.le
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by dsimp [M₀]; positivity
    dsimp [δ]
    rw [hD₀_real]
    nlinarith
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (((R₀ * c ^ k : ℕ) : ℝ) * η ^ k / δ + 1)
  have hT_pos : 1 ≤ T₀ := by
    have : (0 : ℝ) ≤ ((R₀ * c ^ k : ℕ) : ℝ) * η ^ k / δ := by positivity
    have : (1 : ℝ) < (T₀ : ℝ) := by linarith
    exact_mod_cast this.le
  set M₁ : ℕ := T₀ * D₀
  have hM₁_pos : 1 ≤ M₁ := Nat.mul_le_mul hT_pos hD₀_pos
  have hred : Nonempty (ReducedStepCert C A η M₁ k) := by
    let eS1 : Fin S1.card ≃ S1 :=
      (finCongr (Fintype.card_coe S1).symm).trans (Fintype.equivFin S1).symm
    let P_len : ℕ := R₀ * c ^ k + T₀ * S1.card
    let e_mul : Fin (T₀ * S1.card) ≃ Fin T₀ × Fin S1.card := finProdFinEquiv.symm
    refine ⟨{
      len := P_len
      u := Fin.append (fun _ ↦ 0) (fun q ↦ c1.u (eS1 (e_mul q).2).1)
      v := Fin.append (fun _ ↦ k) (fun q ↦ c1.v (eS1 (e_mul q).2).1)
      uv_eq := fun p ↦ by
        rcases h : finSumFinEquiv.symm p with j | q
        · have hp : p = Fin.castAdd _ j := by simpa using congrArg finSumFinEquiv h
          rw [hp, Fin.append_left, Fin.append_left, zero_add]
        · have hp : p = Fin.natAdd _ q := by simpa using congrArg finSumFinEquiv h
          rw [hp, Fin.append_right, Fin.append_right]
          exact c1.uv_eq _
      u_lt := fun p ↦ by
        rcases h : finSumFinEquiv.symm p with j | q
        · have hp : p = Fin.castAdd _ j := by simpa using congrArg finSumFinEquiv h
          rw [hp, Fin.append_left]
          exact hk_pos
        · have hp : p = Fin.natAdd _ q := by simpa using congrArg finSumFinEquiv h
          rw [hp, Fin.append_right]
          have hv_ne := (Finset.mem_filter.mp (eS1 (e_mul q).2).2).2
          have huv := c1.uv_eq (eS1 (e_mul q).2).1
          omega
      le_sum := by
        have hY_eq : Y = ∑ j : Fin S1.card, C ^ c1.u (eS1 j).1 * A ^ c1.v (eS1 j).1 := by
          dsimp [Y]
          rw [← Finset.sum_coe_sort S1]
          exact (Equiv.sum_comp eS1 (fun s : S1 ↦ C ^ c1.u s.1 * A ^ c1.v s.1)).symm
        have hM₁_le : (M₁ : S) * C ^ k ≤ ((T₀ * D₀ + R₀ : ℕ) : S) * C ^ k :=
          IsStrassenPreorder.mul_le_mul_right _ _ (natCast_le_natCast (Nat.le_add_right _ _)) _
        have hR_le : (R₀ : S) * C ^ k ≤ ((R₀ * c ^ k : ℕ) : S) * A ^ k := by
          simpa [Nat.cast_mul, mul_assoc] using mul_le_mul_left (hCr_le k) (R₀ : S)
        refine (hM₁_le.trans (htelescope T₀)).trans
          ((IsStrassenPreorder.add_le_add_right _ _ hR_le _).trans (le_of_eq ?_))
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        congr 1
        · simp [pow_zero, one_mul]
        · have hcomp := Equiv.sum_comp e_mul
            (fun r : Fin T₀ × Fin S1.card ↦ C ^ c1.u (eS1 r.2).1 * A ^ c1.v (eS1 r.2).1)
          rw [hcomp, ← Finset.univ_product_univ, Finset.sum_product]
          simp [← hY_eq]
      weight_le := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        have hleft : (∑ _ : Fin (R₀ * c ^ k), η ^ k) = ((R₀ * c ^ k : ℕ) : ℝ) * η ^ k := by simp
        have hright : (∑ q : Fin (T₀ * S1.card), η ^ c1.v (eS1 (e_mul q).2).1) =
            (T₀ : ℝ) * ∑ i ∈ S1, η ^ c1.v i := by
          have hcomp := Equiv.sum_comp e_mul (fun r : Fin T₀ × Fin S1.card ↦ η ^ c1.v (eS1 r.2).1)
          rw [hcomp, ← Finset.univ_product_univ, Finset.sum_product]
          have h1 : (∑ j : Fin S1.card, η ^ c1.v (eS1 j).1) = ∑ i ∈ S1, η ^ c1.v i := by
            rw [← Finset.sum_coe_sort S1]
            exact Equiv.sum_comp eS1 (fun s : S1 ↦ η ^ c1.v s.1)
          simp [h1]
        rw [hleft, hright, show (M₁ : ℝ) = (T₀ : ℝ) * (D₀ : ℝ) by simp [M₁]]
        have hTδ := mul_lt_mul_of_pos_right hT₀ hδ_pos
        field_simp at hTδ; dsimp [δ] at hTδ; linarith
    }⟩
  obtain ⟨rc⟩ := hred
  have hexpand : ∀ N : ℕ, Nonempty (PowerExpandCert C A η M₁ k N) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hNk : N < k
      · exact ⟨⟨M₁ ^ N, fun _ ↦ N, fun _ ↦ 0, fun _ ↦ Nat.add_zero N, fun _ ↦ hNk,
          by simp, by simp⟩⟩
      · have hkN : k ≤ N := Nat.not_lt.mp hNk
        have hN_sub : ∀ i : Fin rc.len, N - k + rc.u i < N := fun i ↦ by
          have := rc.u_lt i; omega
        have hN_le : ∀ i : Fin rc.len, N - k + rc.u i ≤ N - 1 := fun i ↦ by
          have := hN_sub i; omega
        have hchild : ∀ i : Fin rc.len,
            ∃ (len' : ℕ) (r' w' : Fin len' → ℕ),
              (∀ j, r' j + w' j = N - k + rc.u i) ∧ (∀ j, r' j < k) ∧
              ((M₁ ^ (N - 1) : ℕ) : S) * C ^ (N - k + rc.u i) ≤
                ∑ j : Fin len', C ^ r' j * A ^ w' j ∧
              ∑ j : Fin len', η ^ w' j ≤ (M₁ : ℝ) ^ (N - 1) := by
          intro i
          obtain ⟨ci⟩ := ih (N - k + rc.u i) (hN_sub i)
          set d := (N - 1) - (N - k + rc.u i)
          obtain ⟨len', r', w', hrw, hrlt, hle', hw'⟩ := powerExpandCert_scale ci (M₁ ^ d)
          have hpow_eq : M₁ ^ d * M₁ ^ (N - k + rc.u i) = M₁ ^ (N - 1) := by
            rw [← pow_add, Nat.sub_add_cancel (hN_le i)]
          have hpow_real :
              ((M₁ ^ d : ℕ) : ℝ) * (M₁ : ℝ) ^ (N - k + rc.u i) = (M₁ : ℝ) ^ (N - 1) := by
            rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (hN_le i)]
          exact ⟨len', r', w', hrw, hrlt, hpow_eq ▸ hle', hpow_real ▸ hw'⟩
        choose clen cr cw crw crlt cle cwle using hchild
        let sigEquiv : (Σ i : Fin rc.len, Fin (clen i)) ≃
            Fin (Fintype.card (Σ i : Fin rc.len, Fin (clen i))) := Fintype.equivFin _
        refine ⟨{
          len := Fintype.card (Σ i : Fin rc.len, Fin (clen i))
          r := fun p ↦ cr (sigEquiv.symm p).1 (sigEquiv.symm p).2
          w := fun p ↦ cw (sigEquiv.symm p).1 (sigEquiv.symm p).2 + rc.v (sigEquiv.symm p).1
          rw_eq := fun p ↦ by
            have h1 := crw (sigEquiv.symm p).1 (sigEquiv.symm p).2
            have h2 := rc.uv_eq (sigEquiv.symm p).1
            omega
          r_lt := fun p ↦ crlt (sigEquiv.symm p).1 (sigEquiv.symm p).2
          le_sum := by
            have hN1 : (N - 1) + 1 = N := by omega
            have hNk_eq : k + (N - k) = N := Nat.add_sub_of_le hkN
            calc ((M₁ ^ N : ℕ) : S) * C ^ N
                = ((M₁ ^ (N - 1) : ℕ) : S) * ((M₁ : S) * C ^ k) * C ^ (N - k) := by
                    have hMpow : ((M₁ ^ N : ℕ) : S) = ((M₁ ^ (N - 1) : ℕ) : S) * (M₁ : S) := by
                      conv_lhs => rw [← hN1, pow_succ, Nat.cast_mul]
                    have hCpow : C ^ N = C ^ k * C ^ (N - k) := by
                      conv_lhs => rw [← hNk_eq, pow_add]
                    rw [hMpow, hCpow]
                    ring
              _ ≤ ((M₁ ^ (N - 1) : ℕ) : S) *
                  (∑ i : Fin rc.len, C ^ rc.u i * A ^ rc.v i) * C ^ (N - k) :=
                  IsStrassenPreorder.mul_le_mul_right _ _
                    (mul_le_mul_left rc.le_sum _) _
              _ = ∑ i : Fin rc.len,
                  (((M₁ ^ (N - 1) : ℕ) : S) * C ^ (N - k + rc.u i)) * A ^ rc.v i := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
              _ ≤ ∑ i : Fin rc.len,
                  (∑ j : Fin (clen i), C ^ cr i j * A ^ cw i j) * A ^ rc.v i :=
                  sum_le_sum fun i _ ↦ IsStrassenPreorder.mul_le_mul_right _ _ (cle i) _
              _ = ∑ i : Fin rc.len, ∑ j : Fin (clen i),
                  C ^ cr i j * A ^ (cw i j + rc.v i) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
              _ = ∑ x : Σ i : Fin rc.len, Fin (clen i),
                  C ^ cr x.1 x.2 * A ^ (cw x.1 x.2 + rc.v x.1) :=
                  (Fintype.sum_sigma
                    (f := fun x : Σ i : Fin rc.len, Fin (clen i) ↦
                      C ^ cr x.1 x.2 * A ^ (cw x.1 x.2 + rc.v x.1))).symm
              _ = _ := (Equiv.sum_comp sigEquiv.symm
                  (fun x : Σ i : Fin rc.len, Fin (clen i) ↦
                    C ^ cr x.1 x.2 * A ^ (cw x.1 x.2 + rc.v x.1))).symm
          weight_le := by
            have hN1 : (N - 1) + 1 = N := by omega
            have hcomp := Equiv.sum_comp sigEquiv.symm
              (fun x : Σ i : Fin rc.len, Fin (clen i) ↦ η ^ (cw x.1 x.2 + rc.v x.1))
            rw [hcomp, Fintype.sum_sigma
              (f := fun x : Σ i : Fin rc.len, Fin (clen i) ↦ η ^ (cw x.1 x.2 + rc.v x.1))]
            calc ∑ i : Fin rc.len, ∑ j : Fin (clen i), η ^ (cw i j + rc.v i)
                = ∑ i : Fin rc.len, η ^ rc.v i * ∑ j : Fin (clen i), η ^ cw i j := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
              _ ≤ ∑ i : Fin rc.len, η ^ rc.v i * (M₁ : ℝ) ^ (N - 1) :=
                    Finset.sum_le_sum fun i _ ↦
                      mul_le_mul_of_nonneg_left (cwle i) (by positivity)
              _ = (∑ i : Fin rc.len, η ^ rc.v i) * (M₁ : ℝ) ^ (N - 1) :=
                    (Finset.sum_mul _ _ _).symm
              _ ≤ (M₁ : ℝ) * (M₁ : ℝ) ^ (N - 1) :=
                    mul_le_mul_of_nonneg_right rc.weight_le (by positivity)
              _ = (M₁ : ℝ) ^ N := by rw [mul_comm, ← pow_succ, hN1]
        }⟩
  have h1_lt_η_inv : 1 < η⁻¹ := (one_lt_inv₀ hη).mpr hη1
  have hα_gt1 : 1 < α := lt_trans h1_lt_η_inv hα
  have hαη : 1 < α * η := (inv_lt_iff_one_lt_mul₀ hη).mp hα
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt
    (max 1 (((c ^ k : ℕ) : ℝ) + 1) / (α * η - 1) + 1)
  have hN₀_pos : 1 ≤ N₀ := by
    have : (0 : ℝ) ≤ max 1 (((c ^ k : ℕ) : ℝ) + 1) / (α * η - 1) := by
      exact div_nonneg (by positivity) (by linarith)
    have : (1 : ℝ) < (N₀ : ℝ) := by linarith
    exact_mod_cast this.le
  -- Bernoulli: 1 + N₀ * (α * η - 1) ≤ (α * η) ^ N₀.
  have hbern : ((c ^ k : ℕ) : ℝ) + 1 ≤ (α * η) ^ N₀ := by
    have hstep : ∀ n : ℕ, 1 + (n : ℝ) * (α * η - 1) ≤ (α * η) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hpos_d : 0 ≤ α * η - 1 := by linarith
        have hnn : 0 ≤ (n : ℝ) * (α * η - 1) ^ 2 := by positivity
        calc 1 + ((n + 1 : ℕ) : ℝ) * (α * η - 1)
            = (1 + (n : ℝ) * (α * η - 1)) * (α * η) - (n : ℝ) * (α * η - 1) ^ 2 := by
              push_cast; ring
          _ ≤ (1 + (n : ℝ) * (α * η - 1)) * (α * η) := by linarith
          _ ≤ (α * η) ^ n * (α * η) := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = (α * η) ^ (n + 1) := (pow_succ _ _).symm
    have hmul : max 1 (((c ^ k : ℕ) : ℝ) + 1) < (N₀ : ℝ) * (α * η - 1) := by
      have := mul_lt_mul_of_pos_right hN₀_gt (by linarith : 0 < α * η - 1)
      field_simp [show α * η - 1 ≠ 0 by linarith] at this
      linarith
    have hle_max : ((c ^ k : ℕ) : ℝ) + 1 ≤ max 1 (((c ^ k : ℕ) : ℝ) + 1) := le_max_right _ _
    linarith [hstep N₀]
  have hck_bound : ((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹ + 1 ≤ α ^ N₀ := by
    have hηN_pos : 0 < η ^ N₀ := pow_pos hη N₀
    have hηN_le1 : η ^ N₀ ≤ 1 := pow_le_one₀ hη.le hη1.le
    rw [mul_pow] at hbern
    have hdiv : (((c ^ k : ℕ) : ℝ) + 1) * (η ^ N₀)⁻¹ ≤ α ^ N₀ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hηN_pos]
      exact hbern
    have h1_le : 1 ≤ (η ^ N₀)⁻¹ := one_le_inv₀ hηN_pos |>.mpr hηN_le1
    linarith [show ((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹ + (η ^ N₀)⁻¹ =
      (((c ^ k : ℕ) : ℝ) + 1) * (η ^ N₀)⁻¹ by ring]
  obtain ⟨pe⟩ := hexpand N₀
  have hlen_bound : (pe.len : ℝ) * η ^ N₀ ≤ (M₁ : ℝ) ^ N₀ := by
    have hterm : ∀ i : Fin pe.len, η ^ N₀ ≤ η ^ pe.w i := fun i ↦ by
      have hw_le : pe.w i ≤ N₀ := by have := pe.rw_eq i; omega
      exact pow_le_pow_of_le_one hη.le hη1.le hw_le
    calc (pe.len : ℝ) * η ^ N₀ = ∑ _ : Fin pe.len, η ^ N₀ := by simp
      _ ≤ ∑ i : Fin pe.len, η ^ pe.w i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ (M₁ : ℝ) ^ N₀ := pe.weight_le
  set q₀ : ℕ := Nat.floor (((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹) + 1
  have hq₀_pos : 1 ≤ q₀ := Nat.succ_pos _
  have hq₀_gt : ((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹ < (q₀ : ℝ) := by
    dsimp [q₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hq₀_le_α : (q₀ : ℝ) ≤ α ^ N₀ := by
    have hfl : (Nat.floor (((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹) : ℝ) ≤
        ((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹ := Nat.floor_le (by positivity)
    have hq₀_cast : (q₀ : ℝ) = (Nat.floor (((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹) : ℝ) + 1 := by
      dsimp [q₀]; push_cast; rfl
    linarith [hck_bound]
  have hlen_ck_le : pe.len * c ^ k ≤ M₁ ^ N₀ * q₀ := by
    have hηN_pos : 0 < η ^ N₀ := pow_pos hη N₀
    have hreal : ((pe.len * c ^ k : ℕ) : ℝ) ≤ ((M₁ ^ N₀ * q₀ : ℕ) : ℝ) := by
      have h1 : (pe.len : ℝ) ≤ (M₁ : ℝ) ^ N₀ * (η ^ N₀)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hηN_pos]
        exact hlen_bound
      calc ((pe.len * c ^ k : ℕ) : ℝ)
          = (pe.len : ℝ) * ((c ^ k : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((M₁ : ℝ) ^ N₀ * (η ^ N₀)⁻¹) * ((c ^ k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (M₁ : ℝ) ^ N₀ * (((c ^ k : ℕ) : ℝ) * (η ^ N₀)⁻¹) := by ring
        _ ≤ (M₁ : ℝ) ^ N₀ * (q₀ : ℝ) := mul_le_mul_of_nonneg_left hq₀_gt.le (by positivity)
        _ = ((M₁ ^ N₀ * q₀ : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hreal
  have hcat_base : ((M₁ ^ N₀ : ℕ) : S) * C ^ N₀ ≤
      ((M₁ ^ N₀ : ℕ) : S) * ((q₀ : S) * A ^ N₀) := by
    have hterm_le : ∀ i : Fin pe.len, C ^ pe.r i * A ^ pe.w i ≤ ((c ^ k : ℕ) : S) * A ^ N₀ :=
      fun i ↦ by
        have hr_le : pe.r i ≤ k := (pe.r_lt i).le
        have hcr : c ^ pe.r i ≤ c ^ k := Nat.pow_le_pow_right hc1 hr_le
        calc C ^ pe.r i * A ^ pe.w i
            ≤ (((c ^ pe.r i : ℕ) : S) * A ^ pe.r i) * A ^ pe.w i :=
              IsStrassenPreorder.mul_le_mul_right _ _ (hCr_le (pe.r i)) _
          _ = ((c ^ pe.r i : ℕ) : S) * A ^ (pe.r i + pe.w i) := by rw [mul_assoc, ← pow_add]
          _ = ((c ^ pe.r i : ℕ) : S) * A ^ N₀ := by rw [pe.rw_eq i]
          _ ≤ ((c ^ k : ℕ) : S) * A ^ N₀ :=
              IsStrassenPreorder.mul_le_mul_right _ _ (natCast_le_natCast hcr) _
    calc ((M₁ ^ N₀ : ℕ) : S) * C ^ N₀
        ≤ ∑ i : Fin pe.len, C ^ pe.r i * A ^ pe.w i := pe.le_sum
      _ ≤ ∑ _ : Fin pe.len, ((c ^ k : ℕ) : S) * A ^ N₀ := sum_le_sum fun i _ ↦ hterm_le i
      _ = ((pe.len * c ^ k : ℕ) : S) * A ^ N₀ := by simp [Nat.cast_mul, mul_assoc]
      _ ≤ ((M₁ ^ N₀ * q₀ : ℕ) : S) * A ^ N₀ :=
          IsStrassenPreorder.mul_le_mul_right _ _ (natCast_le_natCast hlen_ck_le) _
      _ = ((M₁ ^ N₀ : ℕ) : S) * ((q₀ : S) * A ^ N₀) := by rw [Nat.cast_mul, mul_assoc]
  have hZ1 : (1 : S) ≤ ((M₁ ^ N₀ : ℕ) : S) := by
    simpa using natCast_le_natCast (S := S) (Nat.one_le_pow N₀ M₁ hM₁_pos)
  refine ⟨((M₁ ^ N₀ * c ^ N₀ : ℕ) : ℝ), ?_, fun m hm ↦ ?_⟩
  · have : 1 ≤ M₁ ^ N₀ * c ^ N₀ :=
      Nat.mul_le_mul (Nat.one_le_pow N₀ M₁ hM₁_pos) (Nat.one_le_pow N₀ c hc1)
    exact_mod_cast this
  · set L : ℕ := m / N₀
    set r : ℕ := m % N₀
    have hm_eq : N₀ * L + r = m := Nat.div_add_mod m N₀
    have hr_lt : r < N₀ := Nat.mod_lt m (by omega)
    set h : ℕ := M₁ ^ N₀ * q₀ ^ L * c ^ r
    have hh_pos : 1 ≤ h :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.one_le_pow N₀ M₁ hM₁_pos) (Nat.one_le_pow L q₀ hq₀_pos))
        (Nat.one_le_pow r c hc1)
    refine ⟨h, hh_pos, ?_, ?_⟩
    · have hcr_le : c ^ r ≤ c ^ N₀ := Nat.pow_le_pow_right hc1 hr_lt.le
      have hqL : ((q₀ ^ L : ℕ) : ℝ) ≤ α ^ (N₀ * L) := by
        rw [Nat.cast_pow, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg q₀) hq₀_le_α L
      have hα_le : α ^ (N₀ * L) ≤ α ^ m := by
        rw [← hm_eq]
        exact pow_le_pow_right₀ hα_gt1.le (Nat.le_add_right _ _)
      calc (h : ℝ) = ((M₁ ^ N₀ : ℕ) : ℝ) * ((q₀ ^ L : ℕ) : ℝ) * ((c ^ r : ℕ) : ℝ) := by
            dsimp [h]; push_cast; ring
        _ ≤ ((M₁ ^ N₀ : ℕ) : ℝ) * α ^ m * ((c ^ N₀ : ℕ) : ℝ) := by
            have hcr_R : ((c ^ r : ℕ) : ℝ) ≤ ((c ^ N₀ : ℕ) : ℝ) := by exact_mod_cast hcr_le
            exact _root_.mul_le_mul
              (mul_le_mul_of_nonneg_left (hqL.trans hα_le) (by positivity))
              hcr_R (by positivity) (by positivity)
        _ = ((M₁ ^ N₀ * c ^ N₀ : ℕ) : ℝ) * α ^ m := by push_cast; ring
    · have hcatL := catalyst_cancel hZ1 hcat_base L
      calc C ^ m = (C ^ N₀) ^ L * C ^ r := by rw [← hm_eq, pow_add, pow_mul]
        _ ≤ (((M₁ ^ N₀ : ℕ) : S) * ((q₀ : S) * A ^ N₀) ^ L) * (((c ^ r : ℕ) : S) * A ^ r) :=
            mul_le_mul hcatL (hCr_le r)
        _ = (h : S) * A ^ m := by
            rw [show h = M₁ ^ N₀ * q₀ ^ L * c ^ r from rfl, ← hm_eq, pow_add, pow_mul, mul_pow]
            push_cast
            ring

/-- **Strassen's Asymptotic Restriction Duality**: `AsymptoticLe a b` holds if and only if
`φ a ≤ φ b` for every `φ : SpectralPoint S`. -/
theorem asymptoticLe_iff_forall_le (a b : S) :
    AsymptoticLe a b ↔ ∀ φ : SpectralPoint S, φ a ≤ φ b := by
  refine ⟨fun hab φ ↦ hab.spectralPoint_le φ, fun hall ↦ ?_⟩
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨φ₀⟩ := nonempty_spectralPoint (S := S)
    have ha_le : φ₀ a ≤ 0 := by simpa using hall φ₀
    have ha0 : a = 0 := (φ₀.apply_eq_zero_iff).mp (le_antisymm ha_le (φ₀.apply_nonneg a))
    subst ha0
    exact AsymptoticLe.refl 0
  · by_cases ha0 : a = 0
    · subst ha0
      refine ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, by simp, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [zero_pow (by omega)]
      exact zero_le _
    · -- Both a ≠ 0 and b ≠ 0.
      have hrate : ∀ α : ℝ, 1 < α → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ m : ℕ, 1 ≤ m →
          ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ K₀ * α ^ m ∧ a ^ m ≤ (h : S) * b ^ m := by
        intro α hα1
        set η : ℝ := (Real.sqrt α)⁻¹
        have hsqrt_gt1 : 1 < Real.sqrt α := (Real.lt_sqrt zero_le_one).mpr (by simpa using hα1)
        have hsqrt_pos : 0 < Real.sqrt α := by linarith
        have hη_pos : 0 < η := inv_pos.mpr hsqrt_pos
        have hη_lt1 : η < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
        have hη_inv_lt : η⁻¹ < α := by
          dsimp [η]
          rw [inv_inv]
          have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (by linarith)
          nlinarith
        have hex_cert : ∃ W ∈ certWeightSet a b η 1, W < 1 := by
          by_contra hno
          push Not at hno
          obtain ⟨φ, hφ⟩ := exists_spectralPoint_of_no_lt_one_cert a b hη_pos hno
          have hφa_pos : 0 < φ a := φ.apply_pos_of_ne_zero ha0
          have hlt : η * φ a < φ a := by nlinarith
          linarith [hall φ]
        obtain ⟨W, hW, hW_lt⟩ := hex_cert
        exact power_bound_of_lt_one_cert hb0 hη_pos hη_lt1 hW hW_lt hη_inv_lt
      have hex_h : ∀ n : ℕ, ∃ h : ℕ, 1 ≤ h ∧ a ^ n ≤ (h : S) * b ^ n := fun n ↦ by
        obtain ⟨c, hc1, hcb⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := a) hb0
        refine ⟨c ^ n, Nat.one_le_pow n c hc1, ?_⟩
        calc a ^ n ≤ ((c : S) * b) ^ n := pow_le_pow_left hcb n
          _ = ((c ^ n : ℕ) : S) * b ^ n := by rw [mul_pow, Nat.cast_pow]
      let h_opt : ℕ → ℕ := fun n ↦ sInf {h : ℕ | 1 ≤ h ∧ a ^ n ≤ (h : S) * b ^ n}
      have hh_spec : ∀ n : ℕ, 1 ≤ h_opt n ∧ a ^ n ≤ (h_opt n : S) * b ^ n := fun n ↦
        let ⟨h, hh⟩ := hex_h n
        Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ a ^ n ≤ (h : S) * b ^ n}) ⟨h, hh⟩
      refine ⟨h_opt, fun n _ ↦ (hh_spec n).1, ?_,
        Filter.Eventually.of_forall fun n ↦ (hh_spec n).2⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      set α : ℝ := Real.exp (ε / 2)
      have hα1 : 1 < α := Real.one_lt_exp_iff.mpr (by linarith)
      obtain ⟨K₀, hK₀1, hbound⟩ := hrate α hα1
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max 1 (2 * Real.log K₀ / ε) + 1)
      refine ⟨N₁, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by
        have : (0 : ℝ) ≤ max 1 (2 * Real.log K₀ / ε) := le_max_of_le_left zero_le_one
        have : (1 : ℝ) < (n : ℝ) := by
          have hle : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact_mod_cast this.le
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      obtain ⟨h_cand, hh1_c, hh_le_K, hh_S⟩ := hbound n hn1
      have hopt_le : h_opt n ≤ h_cand := Nat.sInf_le ⟨hh1_c, hh_S⟩
      have hopt_real_le : (h_opt n : ℝ) ≤ K₀ * α ^ n :=
        (Nat.cast_le.mpr hopt_le).trans hh_le_K
      have hopt_pos : (0 : ℝ) < (h_opt n : ℝ) := by exact_mod_cast (hh_spec n).1
      have hlog_nonneg : 0 ≤ Real.log (h_opt n : ℝ) / (n : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (hh_spec n).1)) hnR_pos.le
      have hlog_le : Real.log (h_opt n : ℝ) ≤ Real.log K₀ + (n : ℝ) * (ε / 2) := by
        have h1 := Real.log_le_log hopt_pos hopt_real_le
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_exp] at h1
        exact h1
      have hK_div : Real.log K₀ / (n : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hnR_pos]
        have hmax_lt : 2 * Real.log K₀ / ε < (n : ℝ) := by
          have hle : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : 2 * Real.log K₀ / ε ≤ max 1 (2 * Real.log K₀ / ε) := le_max_right _ _
          linarith
        have := mul_lt_mul_of_pos_right hmax_lt hε
        field_simp at this
        linarith
      have hdiv_lt : Real.log (h_opt n : ℝ) / (n : ℝ) < ε := by
        calc Real.log (h_opt n : ℝ) / (n : ℝ)
            ≤ (Real.log K₀ + (n : ℝ) * (ε / 2)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hnR_pos.le
          _ = Real.log K₀ / (n : ℝ) + ε / 2 := by
              rw [add_div, mul_div_cancel_left₀ _ hnR_pos.ne']
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hlog_nonneg]
      exact hdiv_lt

/-- **Strassen's Asymptotic Rank Duality (Attainment Form)**: for every `a : S` satisfying
`a = 0 ∨ (1 : S) ≤ a`, `asymptoticRank a` is the attained maximum of `φ a` over
`φ : SpectralPoint S`. -/
theorem isGreatest_spectralPoint_eval {a : S} (ha : a = 0 ∨ (1 : S) ≤ a) :
    IsGreatest (Set.range fun φ : SpectralPoint S ↦ φ a) (asymptoticRank a) := by
  have : Nonempty (SpectralPoint S) := nonempty_spectralPoint
  rcases ha with rfl | ha1
  · obtain ⟨φ₀⟩ := nonempty_spectralPoint (S := S)
    exact ⟨⟨φ₀, by simp⟩, by rintro _ ⟨φ, rfl⟩; simp⟩
  · obtain ⟨φ_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (SpectralPoint.continuous_eval a).continuousOn
    have hge1 : 1 ≤ φ_max a := by simpa using φ_max.apply_mono ha1
    have hle_asymp : φ_max a ≤ asymptoticRank a := spectralPoint_le_asymptoticRank φ_max a
    have hge_asymp : asymptoticRank a ≤ φ_max a := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set α : ℝ := φ_max a + δ
      set γ : ℝ := φ_max a + δ / 2
      have hγ_pos : 0 < γ := by dsimp [γ]; linarith
      have hγ_gt1 : 1 < γ := by dsimp [γ]; linarith
      set η : ℝ := γ⁻¹
      have hη_pos : 0 < η := inv_pos.mpr hγ_pos
      have hη_lt1 : η < 1 := inv_lt_one_of_one_lt₀ hγ_gt1
      have hη_inv_lt : η⁻¹ < α := by dsimp [η, γ, α]; rw [inv_inv]; linarith
      have hex_cert : ∃ W ∈ certWeightSet a 1 η 1, W < 1 := by
        by_contra hno; push Not at hno
        obtain ⟨φ, hφ⟩ := exists_spectralPoint_of_no_lt_one_cert a 1 hη_pos hno
        have h1_le : (1 : ℝ) ≤ η * φ a := by simpa using hφ
        have hγ_le : γ ≤ φ a := by
          dsimp [η] at h1_le; rwa [inv_mul_eq_div, one_le_div hγ_pos] at h1_le
        have hφ_le_max : φ a ≤ φ_max a := hmax (Set.mem_univ φ)
        dsimp [γ] at hγ_le; linarith
      obtain ⟨W, hW, hW_lt⟩ := hex_cert
      obtain ⟨K₀, hK₀1, hbound⟩ :=
        power_bound_of_lt_one_cert one_ne_zero_in_strassen hη_pos hη_lt1 hW hW_lt hη_inv_lt
      have hlim_K : Filter.Tendsto (fun m : ℕ ↦ K₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) * α) Filter.atTop
          (nhds (K₀ ^ (0 : ℝ) * α)) :=
        Filter.Tendsto.mul_const α <|
          ((Real.continuous_const_rpow (by linarith : K₀ ≠ 0)).tendsto 0).comp <|
            (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      rw [Real.rpow_zero, one_mul] at hlim_K
      have hle_seq : ∀ m : ℕ, asymptoticRank a ≤ K₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) * α := fun m ↦ by
        obtain ⟨h, _, hh_le, hh_S⟩ := hbound (m + 1) (Nat.succ_pos m)
        rw [one_pow, mul_one] at hh_S
        have hrk_le : (abstractRank (a ^ (m + 1)) : ℝ) ≤ K₀ * α ^ (m + 1) :=
          (Nat.cast_le.mpr (abstractRank_le_iff.mpr hh_S)).trans hh_le
        calc asymptoticRank a
            ≤ (abstractRank (a ^ (m + 1)) : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
              asymptoticRank_le_rpow a (Nat.succ_ne_zero m)
          _ ≤ (K₀ * α ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hrk_le (by positivity)
          _ = K₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) * α := by
              rw [Real.mul_rpow (by linarith) (by positivity),
                Real.pow_rpow_inv_natCast (by linarith : 0 ≤ α) (Nat.succ_ne_zero m)]
      exact ge_of_tendsto' hlim_K hle_seq
    have heq : φ_max a = asymptoticRank a := le_antisymm hle_asymp hge_asymp
    refine ⟨⟨φ_max, heq⟩, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact spectralPoint_le_asymptoticRank φ a

/-- **Strassen's Asymptotic Rank Duality (`⨆` Form)**: whenever `a = 0 ∨ (1 : S) ≤ a`,
`asymptoticRank a = ⨆ φ : SpectralPoint S, φ a`. -/
theorem asymptoticRank_eq_iSup {a : S} (ha : a = 0 ∨ (1 : S) ≤ a) :
    asymptoticRank a = ⨆ φ : SpectralPoint S, φ a := by
  have : Nonempty (SpectralPoint S) := nonempty_spectralPoint
  obtain ⟨⟨φ_max, hφ_eq⟩, hmax⟩ := isGreatest_spectralPoint_eval ha
  refine le_antisymm ?_ (ciSup_le fun φ ↦ hmax ⟨φ, rfl⟩)
  rw [← hφ_eq]
  exact le_ciSup ⟨asymptoticRank a, fun _ ⟨φ, h⟩ ↦ h ▸ hmax ⟨φ, rfl⟩⟩ φ_max

end DualityProof

/-! ### Private Non-Vacuity Witness -/

private instance instIsStrassenPreorderNat : IsStrassenPreorder ℕ where
  natCast_le_natCast_iff _ _ := Iff.rfl
  add_le_add_right _ _ hab _ := Nat.add_le_add_right hab _
  mul_le_mul_right _ _ hab _ := Nat.mul_le_mul_right _ hab
  exists_le_natCast_mul {a _} hb :=
    ⟨a + 1, Nat.succ_pos a,
      (Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb))⟩

example : asymptoticRank (3 : ℕ) = 3 := by
  rw [asymptoticRank_eq_iSup (.inr (by decide : (1 : ℕ) ≤ 3))]
  have : Nonempty (SpectralPoint ℕ) := nonempty_spectralPoint
  have hval : ∀ φ : SpectralPoint ℕ, φ 3 = 3 := fun φ ↦ by simpa using φ.map_natCast 3
  simp_rw [hval, ciSup_const]

end StrassenPreorder

end PaperLib
