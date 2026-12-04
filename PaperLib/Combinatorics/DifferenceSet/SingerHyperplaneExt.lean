module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Singer Hyperplane Difference Sets

This module constructs the classical Singer hyperplane difference sets in
`ZMod ((q ^ d - 1) / (q - 1))` for every prime power `q` and integer `d ≥ 2`, with parameters
`v = (q ^ d - 1) / (q - 1)`, `k = (q ^ (d - 1) - 1) / (q - 1)`, and
`l = (q ^ (d - 2) - 1) / (q - 1)`. All results are proved using standard Lean axioms.

Given `q = p ^ r` (`p` prime, `r ≥ 1`) and `d ≥ 2`, we realize the finite field `L` of order
`q ^ d` as `GaloisField p (r * d)` and consider the Frobenius fixed subfield
`K = {x : L | x ^ q = x}` of order `q`, over which `L` is a `d`-dimensional vector space.
Choosing a primitive element `g : Lˣ` and a nonzero `K`-linear functional `T : L →ₗ[K] K`,
the hyperplane `ker T` projects to the subset `D = {i : ZMod v | T (g ^ i.val) = 0}`, whose
nonzero translates `ker T ∩ (g ^ r)⁻¹ • ker T` have codimension `2` over `K`, yielding the
exact difference-set parameter `l = (q ^ (d - 2) - 1) / (q - 1)`.

## Main declarations

- `Finset.neZero_singerHyperplaneOrder_of_one_lt`, `Finset.neZero_singerHyperplaneOrder`:
  positivity of the projective point count `(q ^ d - 1) / (q - 1)` for `1 < q` (or
  `IsPrimePow q`) and `2 ≤ d`.
- `Finset.exists_isDifferenceSet_singerHyperplane_prime_pow`: explicit prime-power existence of
  a Singer hyperplane difference set in `ZMod ((q ^ d - 1) / (q - 1))`.
- `Finset.exists_isDifferenceSet_singerHyperplane`: existence of a Singer hyperplane difference
  set for any `IsPrimePow q` and `2 ≤ d`.
- `Finset.singerHyperplaneDiffSet`, `Finset.singerHyperplaneDiffSet_def`: chosen Singer
  hyperplane difference set and its definitional unfolding.
- `Finset.isDifferenceSet_singerHyperplaneDiffSet`, `Finset.card_singerHyperplaneDiffSet`:
  difference-set property and cardinality of `Finset.singerHyperplaneDiffSet`.

## References

- J. Singer (1938), *A theorem in finite projective geometry and some applications to number
  theory*, Trans. Amer. Math. Soc. 43, 377–385.
- T. Beth, D. Jungnickel, and H. Lenz (1999), *Design Theory*, 2nd ed., Cambridge University
  Press, Ch. VI.
-/

public section

namespace Finset

section SingerHyperplaneConstruction

private lemma mul_div_pow_sub_one (q n : ℕ) :
    (q - 1) * ((q ^ n - 1) / (q - 1)) = q ^ n - 1 := by
  have hdvd : q - 1 ∣ q ^ n - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (x := q) (y := 1) (n := n)
  exact Nat.mul_div_cancel' hdvd

private def frobSubfield (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (r : ℕ) :
    Subfield L where
  carrier := {x : L | x ^ (p ^ r) = x}
  zero_mem' := zero_pow (pow_pos (Fact.out : p.Prime).pos r).ne'
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ (p ^ r) = a + b
    change a ^ (p ^ r) = a at ha
    change b ^ (p ^ r) = b at hb
    rw [add_pow_char_pow, ha, hb]
  neg_mem' {a} ha := by
    change (-a) ^ (p ^ r) = -a
    change a ^ (p ^ r) = a at ha
    have h0 : (a + -a) ^ (p ^ r) = 0 := by
      rw [add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos r).ne']
    rw [add_pow_char_pow, ha] at h0
    exact eq_neg_of_add_eq_zero_right h0
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (p ^ r) = a * b
    change a ^ (p ^ r) = a at ha
    change b ^ (p ^ r) = b at hb
    rw [mul_pow, ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹ ^ (p ^ r) = a⁻¹
    change a ^ (p ^ r) = a at ha
    rw [inv_pow, ha]

private lemma mem_frobSubfield {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (r : ℕ)
    {x : L} : x ∈ frobSubfield L p r ↔ x ^ (p ^ r) = x :=
  Iff.rfl

private lemma pow_mem_frobSubfield_iff {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    {r v : ℕ} (hq : 1 < p ^ r) {g : Lˣ} (hord : orderOf g = (p ^ r - 1) * v) (n : ℕ) :
    ((g ^ n : Lˣ) : L) ∈ frobSubfield L p r ↔ v ∣ n := by
  have hq1 : p ^ r - 1 ≠ 0 := by omega
  have hnq : n * p ^ r = n + n * (p ^ r - 1) := by
    calc
      n * p ^ r = n * (1 + (p ^ r - 1)) := by congr 1; omega
      _ = n + n * (p ^ r - 1) := by ring
  rw [mem_frobSubfield, ← Units.val_pow_eq_pow_val, ← pow_mul, hnq, pow_add, ← Units.ext_iff,
    mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, hord, mul_comm (p ^ r - 1) v]
  exact mul_dvd_mul_iff_right hq1

private lemma exists_pow_lt_of_orderOf_eq {L : Type*} [Field L] [Fintype L] {q v : ℕ}
    {g : Lˣ} (hord : orderOf g = (q - 1) * v) (hcard : Fintype.card L = (q - 1) * v + 1)
    (u : Lˣ) : ∃ n < (q - 1) * v, g ^ n = u := by
  classical
  have hinj : Set.InjOn (fun n : ℕ ↦ g ^ n) (range ((q - 1) * v) : Set ℕ) :=
    fun n₁ hn₁ n₂ hn₂ h ↦ by
      rw [mem_coe, mem_range, ← hord] at hn₁ hn₂
      exact pow_injOn_Iio_orderOf hn₁ hn₂ h
  have himg_univ : (range ((q - 1) * v)).image (fun n : ℕ ↦ g ^ n) = univ :=
    eq_univ_of_card _ <| by
      rw [card_image_of_injOn hinj, card_range, Fintype.card_units, hcard, Nat.add_sub_cancel]
  rcases mem_image.mp (himg_univ ▸ mem_univ u) with ⟨n, hn, rfl⟩
  exact ⟨n, mem_range.mp hn, rfl⟩

private lemma card_frobSubfield {L : Type*} [Field L] [Fintype L] (p : ℕ) [Fact p.Prime]
    [CharP L p] {r v : ℕ} [Fintype (frobSubfield L p r)] (hq : 1 < p ^ r) {g : Lˣ}
    (hord : orderOf g = (p ^ r - 1) * v) (hcard : Fintype.card L = (p ^ r - 1) * v + 1) :
    Fintype.card (frobSubfield L p r) = p ^ r := by
  classical
  set K := frobSubfield L p r
  have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (hord ▸ orderOf_pos g)
  have hbij : #((univ : Finset K).erase 0) = #(range (p ^ r - 1)) := by
    refine (card_bij (fun (j : ℕ) (_ : j ∈ range (p ^ r - 1)) ↦
      (⟨((g ^ (j * v) : Lˣ) : L),
        (pow_mem_frobSubfield_iff p hq hord (j * v)).mpr (dvd_mul_left v j)⟩ : K))
      ?_ ?_ ?_).symm
    · intro j _
      rw [mem_erase]
      exact ⟨fun h ↦ Units.ne_zero (g ^ (j * v)) (congrArg Subtype.val h), mem_univ _⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_range] at hj₁ hj₂
      have hval : ((g ^ (j₁ * v) : Lˣ) : L) = ((g ^ (j₂ * v) : Lˣ) : L) :=
        congrArg Subtype.val heq
      exact Nat.eq_of_mul_eq_mul_right hv_pos (pow_injOn_Iio_orderOf
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₁ hv_pos)
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₂ hv_pos) (Units.ext hval))
    · intro c hc
      rw [mem_erase] at hc
      have hc0 : (c : L) ≠ 0 := fun h ↦ hc.1 (Subtype.ext h)
      rcases exists_pow_lt_of_orderOf_eq hord hcard (Units.mk0 (c : L) hc0) with ⟨n, hn, hgn⟩
      have hmem : ((g ^ n : Lˣ) : L) ∈ K := by
        rw [hgn]; exact c.2
      rcases (pow_mem_frobSubfield_iff p hq hord n).mp hmem with ⟨j, rfl⟩
      refine ⟨j, mem_range.mpr (by nlinarith), Subtype.ext ?_⟩
      change ((g ^ (j * v) : Lˣ) : L) = (c : L)
      rw [mul_comm j v, hgn]
      rfl
  have h1 := card_erase_add_one (mem_univ (0 : K))
  rw [hbij, card_range, card_univ] at h1
  convert (by omega : Fintype.card K = p ^ r)

private lemma finrank_frobSubfield {L : Type*} [Field L] [Fintype L] (p : ℕ) [Fact p.Prime]
    [CharP L p] {r d v : ℕ} (hq : 1 < p ^ r) {g : Lˣ}
    (hord : orderOf g = (p ^ r - 1) * v) (hcard_v : Fintype.card L = (p ^ r - 1) * v + 1)
    (hcard_d : Fintype.card L = (p ^ r) ^ d) :
    Module.finrank (frobSubfield L p r) L = d := by
  have : Fintype (frobSubfield L p r) := Fintype.ofFinite _
  have hpow := Module.card_eq_pow_finrank (K := frobSubfield L p r) (V := L)
  rw [hcard_d, card_frobSubfield p hq hord hcard_v] at hpow
  exact (Nat.pow_right_injective hq hpow).symm

private lemma card_filter_erase_zero_eq_mul {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] {r v : ℕ} [NeZero v]
    (hq : 1 < p ^ r) {g : Lˣ} (hord : orderOf g = (p ^ r - 1) * v)
    (hcard : Fintype.card L = (p ^ r - 1) * v + 1)
    (P : L → Prop) [DecidablePred P]
    (hP : ∀ c : frobSubfield L p r, c ≠ 0 → ∀ x : L, P ((c : L) * x) ↔ P x) :
    #((univ.erase (0 : L)).filter P) =
      (p ^ r - 1) * #(univ.filter fun i : ZMod v ↦ P ((g ^ i.val : Lˣ) : L)) := by
  classical
  set K := frobSubfield L p r
  have : Fintype K := Fintype.ofFinite _
  set S : Finset (ZMod v) := univ.filter fun i : ZMod v ↦ P ((g ^ i.val : Lˣ) : L)
  have hKcard : #((univ : Finset K).erase 0) = p ^ r - 1 := by
    have h1 := card_erase_add_one (mem_univ (0 : K))
    rw [card_univ, card_frobSubfield p hq hord hcard] at h1
    omega
  rw [← hKcard, ← card_product]
  refine (card_bij (fun (ci : K × ZMod v) _ ↦ (ci.1 : L) * ((g ^ ci.2.val : Lˣ) : L))
    ?_ ?_ ?_).symm
  · rintro ⟨c, i⟩ hci
    rw [mem_product, mem_erase] at hci
    have hc0 : (c : L) ≠ 0 := fun h ↦ hci.1.1 (Subtype.ext h)
    have hPi : P ((g ^ i.val : Lˣ) : L) := (mem_filter.mp hci.2).2
    rw [mem_filter, mem_erase]
    exact ⟨⟨mul_ne_zero hc0 (Units.ne_zero _), mem_univ _⟩, (hP c hci.1.1 _).mpr hPi⟩
  · rintro ⟨c₁, i₁⟩ h₁ ⟨c₂, i₂⟩ h₂ (heq : (c₁ : L) * ((g ^ i₁.val : Lˣ) : L) =
      (c₂ : L) * ((g ^ i₂.val : Lˣ) : L))
    rw [mem_product, mem_erase] at h₁ h₂
    have hc₁0 : (c₁ : L) ≠ 0 := fun h ↦ h₁.1.1 (Subtype.ext h)
    have hc₂0 : (c₂ : L) ≠ 0 := fun h ↦ h₂.1.1 (Subtype.ext h)
    have hi_val : i₁.val = i₂.val := by
      rcases le_total i₁.val i₂.val with hle | hle
      · have hmul : ((g ^ i₁.val : Lˣ) : L) * ((g ^ (i₂.val - i₁.val) : Lˣ) : L) =
            ((g ^ i₂.val : Lˣ) : L) := by
          rw [← Units.val_mul, ← pow_add, Nat.add_sub_of_le hle]
        have hratio : ((g ^ (i₂.val - i₁.val) : Lˣ) : L) = (c₁ : L) * (c₂ : L)⁻¹ := by
          apply mul_left_cancel₀ (Units.ne_zero (g ^ i₁.val))
          rw [hmul]
          calc
            ((g ^ i₂.val : Lˣ) : L) = (c₂ : L)⁻¹ * ((c₂ : L) * ((g ^ i₂.val : Lˣ) : L)) := by
              rw [inv_mul_cancel_left₀ hc₂0]
            _ = (c₂ : L)⁻¹ * ((c₁ : L) * ((g ^ i₁.val : Lˣ) : L)) := by rw [heq]
            _ = ((g ^ i₁.val : Lˣ) : L) * ((c₁ : L) * (c₂ : L)⁻¹) := by ring
        have hmem : ((g ^ (i₂.val - i₁.val) : Lˣ) : L) ∈ K := by
          rw [hratio]; exact K.mul_mem c₁.2 (K.inv_mem c₂.2)
        have hdvd : v ∣ i₂.val - i₁.val := (pow_mem_frobSubfield_iff p hq hord _).mp hmem
        have hlt : i₂.val - i₁.val < v := lt_of_le_of_lt (Nat.sub_le _ _) i₂.val_lt
        have hzero : i₂.val - i₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hmul : ((g ^ i₂.val : Lˣ) : L) * ((g ^ (i₁.val - i₂.val) : Lˣ) : L) =
            ((g ^ i₁.val : Lˣ) : L) := by
          rw [← Units.val_mul, ← pow_add, Nat.add_sub_of_le hle]
        have hratio : ((g ^ (i₁.val - i₂.val) : Lˣ) : L) = (c₂ : L) * (c₁ : L)⁻¹ := by
          apply mul_left_cancel₀ (Units.ne_zero (g ^ i₂.val))
          rw [hmul]
          calc
            ((g ^ i₁.val : Lˣ) : L) = (c₁ : L)⁻¹ * ((c₁ : L) * ((g ^ i₁.val : Lˣ) : L)) := by
              rw [inv_mul_cancel_left₀ hc₁0]
            _ = (c₁ : L)⁻¹ * ((c₂ : L) * ((g ^ i₂.val : Lˣ) : L)) := by rw [heq]
            _ = ((g ^ i₂.val : Lˣ) : L) * ((c₂ : L) * (c₁ : L)⁻¹) := by ring
        have hmem : ((g ^ (i₁.val - i₂.val) : Lˣ) : L) ∈ K := by
          rw [hratio]; exact K.mul_mem c₂.2 (K.inv_mem c₁.2)
        have hdvd : v ∣ i₁.val - i₂.val := (pow_mem_frobSubfield_iff p hq hord _).mp hmem
        have hlt : i₁.val - i₂.val < v := lt_of_le_of_lt (Nat.sub_le _ _) i₁.val_lt
        have hzero : i₁.val - i₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    have hi : i₁ = i₂ := ZMod.val_injective v hi_val
    subst hi
    have hc : c₁ = c₂ := Subtype.ext (mul_right_cancel₀ (Units.ne_zero (g ^ i₁.val)) heq)
    exact Prod.ext hc rfl
  · intro x hx
    rw [mem_filter, mem_erase] at hx
    rcases exists_pow_lt_of_orderOf_eq hord hcard (Units.mk0 x hx.1.1) with ⟨n, _, hgn⟩
    let i : ZMod v := (n % v : ℕ)
    have hival : i.val = n % v := by
      dsimp [i]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt n (NeZero.pos v))]
    let c : K := ⟨((g ^ (v * (n / v)) : Lˣ) : L),
      (pow_mem_frobSubfield_iff p hq hord (v * (n / v))).mpr (dvd_mul_right v _)⟩
    have hc0 : c ≠ 0 := fun h ↦ Units.ne_zero (g ^ (v * (n / v))) (congrArg Subtype.val h)
    have hmul : (c : L) * ((g ^ i.val : Lˣ) : L) = x := by
      change ((g ^ (v * (n / v)) : Lˣ) : L) * ((g ^ i.val : Lˣ) : L) = x
      rw [← Units.val_mul, ← pow_add, hival, Nat.div_add_mod, hgn]
      rfl
    have hPi : P ((g ^ i.val : Lˣ) : L) := (hP c hc0 _).mp (hmul.symm ▸ hx.2)
    refine ⟨(c, i), mem_product.mpr ⟨mem_erase.mpr ⟨hc0, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hPi⟩⟩, hmul⟩

private lemma card_filter_pow_mem_submodule {L : Type*} [Field L] [Fintype L]
    (p : ℕ) [Fact p.Prime] [CharP L p] {r v : ℕ} [NeZero v]
    (hq : 1 < p ^ r) {g : Lˣ} (hord : orderOf g = (p ^ r - 1) * v)
    (hcard : Fintype.card L = (p ^ r - 1) * v + 1)
    (W : Submodule (frobSubfield L p r) L) [DecidablePred (· ∈ W)] :
    #(univ.filter fun i : ZMod v ↦ ((g ^ i.val : Lˣ) : L) ∈ W) =
      ((p ^ r) ^ Module.finrank (frobSubfield L p r) W - 1) / (p ^ r - 1) := by
  classical
  have : Fintype (frobSubfield L p r) := Fintype.ofFinite _
  have hP : ∀ c : frobSubfield L p r, c ≠ 0 → ∀ x : L, (c : L) * x ∈ W ↔ x ∈ W :=
    fun c hc x ↦ by
      change c • x ∈ W ↔ x ∈ W
      exact ⟨fun hcx ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hcx,
        fun hx ↦ W.smul_mem c hx⟩
  have horb := card_filter_erase_zero_eq_mul p hq hord hcard (· ∈ W) hP
  have hWcard : #(univ.filter (· ∈ W)) = (p ^ r) ^ Module.finrank (frobSubfield L p r) W := by
    have h1 : #(univ.filter (· ∈ W)) = Fintype.card W := by
      simpa using (Fintype.card_subtype (· ∈ W)).symm
    rw [h1, Module.card_eq_pow_finrank (K := frobSubfield L p r) (V := W),
      card_frobSubfield p hq hord hcard]
  have herase : #((univ.erase (0 : L)).filter (· ∈ W)) =
      (p ^ r) ^ Module.finrank (frobSubfield L p r) W - 1 := by
    have heq : (univ.erase (0 : L)).filter (· ∈ W) = (univ.filter (· ∈ W)).erase 0 := by
      ext x; simp [and_comm]
    rw [heq]
    have h0 : (0 : L) ∈ univ.filter (· ∈ W) := mem_filter.mpr ⟨mem_univ _, W.zero_mem⟩
    have h1 := card_erase_add_one h0
    rw [hWcard] at h1
    omega
  rw [herase, ← mul_div_pow_sub_one (p ^ r) (Module.finrank (frobSubfield L p r) W)] at horb
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ r - 1) horb.symm

private lemma finrank_ker_eq_sub_one {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [Module.Finite K L] {T : L →ₗ[K] K} {u : L} (hu : T u = 1) :
    Module.finrank K (LinearMap.ker T) = Module.finrank K L - 1 := by
  have hrange : LinearMap.range T = ⊤ := by
    rw [eq_top_iff]
    intro a _
    exact ⟨a • u, by simp [hu]⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top, Module.finrank_self] at hsum
  omega

private lemma finrank_ker_inf_ker_mulLeft_eq {L : Type*} [Field L] (K : Subfield L)
    [Module.Finite K L] {T : L →ₗ[K] K} {u : L} (hu : T u = 1) {x : L} (hx : x ∉ K)
    (hd : 2 ≤ Module.finrank K L) :
    Module.finrank K
      (LinearMap.ker T ⊓ LinearMap.ker (T.comp (LinearMap.mulLeft K x)) : Submodule K L) =
      Module.finrank K L - 2 := by
  set S : L →ₗ[K] K := T.comp (LinearMap.mulLeft K x)
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ K.zero_mem)
  have hSu : S (x⁻¹ * u) = 1 := by
    change T (x * (x⁻¹ * u)) = 1
    rw [mul_inv_cancel_left₀ hx0, hu]
  have hT_dim : Module.finrank K (LinearMap.ker T) = Module.finrank K L - 1 :=
    finrank_ker_eq_sub_one hu
  have hS_dim : Module.finrank K (LinearMap.ker S) = Module.finrank K L - 1 :=
    finrank_ker_eq_sub_one hSu
  have hne : LinearMap.ker T ≠ LinearMap.ker S := by
    intro hker
    set c : K := T (x * u)
    have hxc0 : x - (c : L) ≠ 0 := by
      intro h0
      exact hx ((sub_eq_zero.mp h0).symm ▸ c.2)
    have hvan : ∀ y : L, T ((x - (c : L)) * y) = 0 := by
      intro y
      have hy : y - T y • u ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
      rw [hker, LinearMap.mem_ker] at hy
      have hxy : x * (T y • u) = T y • (x * u) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      have hy' : T (x * y) - T y * c = 0 := by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_sub, hxy, map_sub, map_smul,
          smul_eq_mul] at hy
        exact hy
      have hmul : (x - (c : L)) * y = x * y - c • y := by
        rw [sub_mul]; rfl
      rw [hmul, map_sub, map_smul, smul_eq_mul, mul_comm c (T y)]
      exact hy'
    have h0 := hvan ((x - (c : L))⁻¹ * u)
    rw [mul_inv_cancel_left₀ hxc0, hu] at h0
    exact one_ne_zero h0
  have hnotle : ¬ (LinearMap.ker S ≤ LinearMap.ker T) := fun hle ↦
    hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS_dim, hT_dim])).symm
  have hlt : LinearMap.ker T < LinearMap.ker T ⊔ LinearMap.ker S :=
    lt_of_le_of_ne le_sup_left (fun heq ↦ hnotle (heq ▸ le_sup_right))
  have hsup_gt : Module.finrank K (LinearMap.ker T) <
      Module.finrank K (LinearMap.ker T ⊔ LinearMap.ker S : Submodule K L) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank K (LinearMap.ker T ⊔ LinearMap.ker S : Submodule K L) ≤
      Module.finrank K L := Submodule.finrank_le _
  have hsup_eq : Module.finrank K (LinearMap.ker T ⊔ LinearMap.ker S : Submodule K L) =
      Module.finrank K L := by omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) (LinearMap.ker S)
  rw [hsup_eq, hT_dim, hS_dim] at hsum
  omega

private lemma card_filter_sub_eq_card_filter_add_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (r : G) :
    #((D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = r) = #(D.filter fun i ↦ i + r ∈ D) := by
  refine (card_bij (fun (i : G) _ ↦ (i + r, i)) ?_ ?_ ?_).symm
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_product.mpr ⟨hi.2, hi.1⟩, add_sub_cancel_left i r⟩
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨a, b⟩ hab
    rw [mem_filter, mem_product] at hab
    have ha : b + r = a := by
      rw [← hab.2, add_sub_cancel]
    refine ⟨b, mem_filter.mpr ⟨hab.1.2, ha.symm ▸ hab.1.1⟩, Prod.ext ha rfl⟩

/-- The projective point count `(q ^ d - 1) / (q - 1)` is nonzero whenever `1 < q` and
`2 ≤ d`. -/
theorem neZero_singerHyperplaneOrder_of_one_lt {q d : ℕ} (hq : 1 < q) (hd : 2 ≤ d) :
    NeZero ((q ^ d - 1) / (q - 1)) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hmul : (q - 1) * ((q ^ d - 1) / (q - 1)) = q ^ d - 1 := mul_div_pow_sub_one q d
  have hqd_gt : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  rw [h0, mul_zero] at hmul
  omega

/-- The projective point count `(q ^ d - 1) / (q - 1)` is nonzero whenever `q` is a prime power
and `2 ≤ d`. -/
theorem neZero_singerHyperplaneOrder {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    NeZero ((q ^ d - 1) / (q - 1)) :=
  neZero_singerHyperplaneOrder_of_one_lt hq.one_lt hd

/-- **Singer's hyperplane difference-set theorem (prime-power form)**: for every prime `p`,
positive exponent `r`, and dimension `d ≥ 2`, setting `q = p ^ r`, `v = (q ^ d - 1) / (q - 1)`,
`k = (q ^ (d - 1) - 1) / (q - 1)`, and `l = (q ^ (d - 2) - 1) / (q - 1)`, there exists a
`(v, k, l)`-difference set in `ZMod v`. -/
theorem exists_isDifferenceSet_singerHyperplane_prime_pow (p r d : ℕ) (hp : p.Prime)
    (hr : 0 < r) (hd : 2 ≤ d) :
    let q := p ^ r
    let v := (q ^ d - 1) / (q - 1)
    let k := (q ^ (d - 1) - 1) / (q - 1)
    let l := (q ^ (d - 2) - 1) / (q - 1)
    have : NeZero v := neZero_singerHyperplaneOrder_of_one_lt (one_lt_pow₀ hp.one_lt hr.ne') hd
    ∃ D : Finset (ZMod v), D.IsDifferenceSet v k l := by
  classical
  intro q v k l _
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hr.ne'
  have hmul_v : (q - 1) * v = q ^ d - 1 := mul_div_pow_sub_one q d
  have hqd_gt : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  let L := GaloisField p (r * d)
  cases nonempty_fintype L
  have hcard_d : Fintype.card L = q ^ d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (r * d) (by positivity)]
    dsimp [q]
    rw [pow_mul]
  have hcard_v : Fintype.card L = (q - 1) * v + 1 := by
    rw [hcard_d, hmul_v]
    omega
  rcases IsCyclic.exists_generator (α := Lˣ) with ⟨g, hg⟩
  have hord : orderOf g = (q - 1) * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card,
      Fintype.card_units, hcard_v, Nat.add_sub_cancel]
  set K := frobSubfield L p r
  have hfinrank : Module.finrank K L = d := finrank_frobSubfield p hq hord hcard_v hcard_d
  let b := Module.finBasis K L
  let idx0 : Fin (Module.finrank K L) := ⟨0, by omega⟩
  let T : L →ₗ[K] K := b.coord idx0
  let u : L := b idx0
  have hu : T u = 1 := by
    dsimp [T, u]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let D : Finset (ZMod v) :=
    univ.filter fun i : ZMod v ↦ ((g ^ i.val : Lˣ) : L) ∈ LinearMap.ker T
  refine ⟨D, ?_⟩
  rw [isDifferenceSet_iff]
  refine ⟨ZMod.card v, ?_, ?_⟩
  · have hDcard := card_filter_pow_mem_submodule p hq hord hcard_v (LinearMap.ker T)
    rw [finrank_ker_eq_sub_one hu, hfinrank] at hDcard
    exact hDcard
  · intro s hs
    rw [card_filter_sub_eq_card_filter_add_mem]
    set x : L := ((g ^ s.val : Lˣ) : L)
    set S : L →ₗ[K] K := T.comp (LinearMap.mulLeft K x)
    have hs_pos : 0 < s.val := by
      by_contra h0
      have hs0 : s.val = 0 := Nat.eq_zero_of_not_pos h0
      exact hs (ZMod.val_injective v (by simpa using hs0))
    have hx_not_mem : x ∉ K := by
      rw [pow_mem_frobSubfield_iff p hq hord s.val]
      exact Nat.not_dvd_of_pos_of_lt hs_pos s.val_lt
    have hfilter_eq : D.filter (fun i ↦ i + s ∈ D) =
        univ.filter fun i : ZMod v ↦
          ((g ^ i.val : Lˣ) : L) ∈ (LinearMap.ker T ⊓ LinearMap.ker S : Submodule K L) := by
      ext i
      simp only [D, mem_filter, mem_univ, true_and, Submodule.mem_inf]
      refine and_congr_right fun _ ↦ ?_
      have hmod : i.val + s.val = v * ((i.val + s.val) / v) + (i + s).val := by
        rw [ZMod.val_add, Nat.div_add_mod]
      let c : K := ⟨((g ^ (v * ((i.val + s.val) / v)) : Lˣ) : L),
        (pow_mem_frobSubfield_iff p hq hord _).mpr (dvd_mul_right v _)⟩
      have hc0 : c ≠ 0 := fun h ↦
        Units.ne_zero (g ^ (v * ((i.val + s.val) / v))) (congrArg Subtype.val h)
      have hmul : x * ((g ^ i.val : Lˣ) : L) = c • ((g ^ (i + s).val : Lˣ) : L) := by
        change ((g ^ s.val : Lˣ) : L) * ((g ^ i.val : Lˣ) : L) =
          ((g ^ (v * ((i.val + s.val) / v)) : Lˣ) : L) * ((g ^ (i + s).val : Lˣ) : L)
        rw [← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add]
        congr 2
        rw [add_comm s.val i.val]
        exact hmod
      change ((g ^ (i + s).val : Lˣ) : L) ∈ LinearMap.ker T ↔
        x * ((g ^ i.val : Lˣ) : L) ∈ LinearMap.ker T
      rw [hmul, LinearMap.mem_ker, LinearMap.mem_ker, map_smul, smul_eq_mul, mul_eq_zero,
        or_iff_right hc0]
    rw [hfilter_eq]
    have hinf_card :=
      card_filter_pow_mem_submodule p hq hord hcard_v (LinearMap.ker T ⊓ LinearMap.ker S)
    rw [finrank_ker_inf_ker_mulLeft_eq K hu hx_not_mem (by omega), hfinrank] at hinf_card
    exact hinf_card

/-- **Singer's hyperplane difference-set theorem**: for every prime power `q` and integer
`d ≥ 2`, there exists a difference set in `ZMod ((q ^ d - 1) / (q - 1))` with parameters
`((q ^ d - 1) / (q - 1), (q ^ (d - 1) - 1) / (q - 1), (q ^ (d - 2) - 1) / (q - 1))`. -/
theorem exists_isDifferenceSet_singerHyperplane {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
    ∃ D : Finset (ZMod ((q ^ d - 1) / (q - 1))),
      D.IsDifferenceSet ((q ^ d - 1) / (q - 1)) ((q ^ (d - 1) - 1) / (q - 1))
        ((q ^ (d - 2) - 1) / (q - 1)) := by
  rcases hq with ⟨p, r, hp, hr, rfl⟩
  exact exists_isDifferenceSet_singerHyperplane_prime_pow p r d hp.nat_prime hr hd

/-- A chosen Singer hyperplane difference set in `ZMod ((q ^ d - 1) / (q - 1))` when `q` is a
prime power and `2 ≤ d`, and `∅` otherwise. -/
noncomputable def singerHyperplaneDiffSet (q d : ℕ) :
    Finset (ZMod ((q ^ d - 1) / (q - 1))) :=
  by classical exact
    if h : IsPrimePow q ∧ 2 ≤ d then
      (exists_isDifferenceSet_singerHyperplane h.1 h.2).choose
    else ∅

/-- Definitional unfolding of `Finset.singerHyperplaneDiffSet`. -/
lemma singerHyperplaneDiffSet_def (q d : ℕ) :
    singerHyperplaneDiffSet q d =
      by classical exact
        if h : IsPrimePow q ∧ 2 ≤ d then
          (exists_isDifferenceSet_singerHyperplane h.1 h.2).choose
        else ∅ := by
  rfl

/-- When `q` is a prime power and `2 ≤ d`, `Finset.singerHyperplaneDiffSet q d` is a
`((q ^ d - 1) / (q - 1), (q ^ (d - 1) - 1) / (q - 1), (q ^ (d - 2) - 1) / (q - 1))`-difference
set in `ZMod ((q ^ d - 1) / (q - 1))`. -/
theorem isDifferenceSet_singerHyperplaneDiffSet {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
    (singerHyperplaneDiffSet q d).IsDifferenceSet ((q ^ d - 1) / (q - 1))
      ((q ^ (d - 1) - 1) / (q - 1)) ((q ^ (d - 2) - 1) / (q - 1)) := by
  classical
  simpa only [singerHyperplaneDiffSet_def, hq, hd, and_self, ↓reduceDIte] using
    (exists_isDifferenceSet_singerHyperplane hq hd).choose_spec

/-- When `q` is a prime power and `2 ≤ d`, `Finset.singerHyperplaneDiffSet q d` has cardinality
`(q ^ (d - 1) - 1) / (q - 1)`. -/
@[simp, grind =]
theorem card_singerHyperplaneDiffSet {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    #(singerHyperplaneDiffSet q d) = (q ^ (d - 1) - 1) / (q - 1) := by
  have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
  exact (isDifferenceSet_singerHyperplaneDiffSet hq hd).card

end SingerHyperplaneConstruction

end Finset

end

namespace Finset

-- Concrete check (`q = 2`, `d = 3`): `(7, 3, 1)`-difference set in `ZMod 7`.
example : IsDifferenceSet (G := ZMod 7) 7 3 1 (singerHyperplaneDiffSet 2 3) := by
  have hq : IsPrimePow 2 := Nat.prime_two.isPrimePow
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 3) (by decide)

-- Concrete check (`q = 4`, `d = 4`): `(85, 21, 5)`-difference set in `ZMod 85`.
example : IsDifferenceSet (G := ZMod 85) 85 21 5 (singerHyperplaneDiffSet 4 4) := by
  have hq : IsPrimePow 4 := by
    simpa using (Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 4) (by decide)

-- Concrete check (`q = 3`, `d = 2`): `(4, 1, 0)`-difference set in `ZMod 4`.
example : IsDifferenceSet (G := ZMod 4) 4 1 0 (singerHyperplaneDiffSet 3 2) := by
  have hq : IsPrimePow 3 := Nat.prime_three.isPrimePow
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 2) (by decide)

end Finset
