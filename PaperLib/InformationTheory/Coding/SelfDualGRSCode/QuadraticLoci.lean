module

public import PaperLib.InformationTheory.Coding.SelfDualGRSCode.NodalKernel

import Mathlib.FieldTheory.Finite.GaloisField
import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import PaperLib.InformationTheory.Coding.SelfDualGRSCode.InftyExtended

/-!
# Explicit Quadratic-Extension Evaluation Loci for MDS Self-Dual GRS Codes

This module constructs three explicit families of evaluation loci over quadratic finite field
extensions `E / K` (`Module.finrank K E = 2`) that yield Maximum Distance Separable (`IsMDS`)
Euclidean self-dual Generalized Reed–Solomon codes via subfield-kernel descent and nodal-product
factorization.

## Main definitions

* `PaperLib.Coding.rootsAddZeroLocus`: evaluation locus consisting of `0` together with the powers
  of a primitive `(n - 1)`-th root of unity.
* `PaperLib.Coding.cosetGRSPoint`: evaluation map indexing unions of additive cosets of a subfield
  inside a quadratic extension.

## Main results

* **Subfield evaluation loci** (`PaperLib.Coding.frobPowMatrix_grsParityVandermonde_of_mem_range`,
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_of_le_card_subfield`): even block lengths
  `2 ≤ n ≤ Fintype.card K`.
* **Zero plus `(n - 1)`-th roots of unity** (`PaperLib.Coding.subfield_ker_rootsAddZeroLocus`,
  `PaperLib.Coding.areRowEquiv_frobPowMatrix_rootsAddZeroLocus`,
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_of_sub_one_dvd_card_sub_one`): even block lengths
  `n ≥ 2` satisfying `(n - 1) ∣ (Fintype.card E - 1)`.
* **Multiplicative–additive coset loci**
  (`PaperLib.Coding.exists_isSquare_pow_card_sub_one_eq_neg_one`,
  `PaperLib.Coding.prod_sub_cosetGRSPoint_eq`,
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_two_mul_card_subfield`): block lengths
  `n = 2 * t * Fintype.card K` for `1 ≤ t ≤ (Fintype.card K - 1) / 2` when
  `Fintype.card K % 4 = 3`.

## References

* A. Zhang and K. Feng, *A Unified Approach to Construct MDS Self-Dual Codes via Reed-Solomon
  Codes*, IEEE Trans. Inform. Theory **66** (2020), no. 6, 3650–3656,
  DOI: 10.1109/TIT.2020.2963975.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  DOI: 10.1017/CBO9780511525926.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
-/

public section

noncomputable section

open Module Polynomial Matrix
open scoped Matrix

namespace PaperLib.Coding

open TauCeti

/-! ### Family 1: Subfield evaluation locus -/

section SubfieldLocus

/-- Subfield evaluation locus: when `α : ι → E` takes values in `Set.range (algebraMap K E)`,
`frobPowMatrix (Fintype.card K) (grsParityVandermonde α) = grsParityVandermonde α`. -/
theorem frobPowMatrix_grsParityVandermonde_of_mem_range
    {K E ι : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] [Fintype ι]
    {α : ι → E} (hα_mem : ∀ i : ι, α i ∈ Set.range (algebraMap K E)) :
    frobPowMatrix (Fintype.card K) (grsParityVandermonde α) = grsParityVandermonde α := by
  ext r i
  simp only [frobPowMatrix_apply, grsParityVandermonde_apply]
  rw [← pow_mul, mul_comm (r : ℕ), pow_mul,
    (PaperLib.FiniteField.mem_range_algebraMap_iff_pow_card_eq (α i)).mp (hα_mem i)]

/-- Family 1 (subfield locus): over a quadratic finite field extension `E / K`
(`Module.finrank K E = 2`), for every even `n` with `2 ≤ n ≤ Fintype.card K`, there exist an
injective locus `α : Fin n → E` and multipliers `v : Fin n → Eˣ` such that `grsCode α v (n / 2)`
is MDS and Euclidean self-dual. -/
theorem exists_mds_isSelfDual_grsCode_of_le_card_subfield
    {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E] [DecidableEq E]
    (hdeg : Module.finrank K E = 2) {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n)
    (hle : n ≤ Fintype.card K) :
    ∃ (α : Fin n → E) (v : Fin n → Eˣ),
      Function.Injective α ∧ IsMDS (grsCode α v (n / 2)) ∧ (grsCode α v (n / 2)).IsSelfDual := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let embK : Fin n ↪ K :=
    (Fin.castLEEmb hle).trans (Fintype.equivFin K).symm.toEmbedding
  let α : Fin n → E := fun i ↦ algebraMap K E (embK i)
  have hα : Function.Injective α := (algebraMap K E).injective.comp embK.injective
  have heq : frobPowMatrix (Fintype.card K) (grsParityVandermonde α) = grsParityVandermonde α :=
    frobPowMatrix_grsParityVandermonde_of_mem_range (K := K) fun i ↦ ⟨embK i, rfl⟩
  have hrow : AreRowEquiv (grsParityVandermonde α)
      (frobPowMatrix (Fintype.card K) (grsParityVandermonde α)) :=
    (areRowEquiv_def _ _).mpr ⟨1, isUnit_one, by rw [Matrix.one_mul, heq]⟩
  obtain ⟨w, hw0, hker⟩ :=
    (exists_ne_zero_subfield_ker_iff_areRowEquiv_frobPowMatrix (K := K) hdeg
      (linearIndependent_row_grsParityVandermonde hα)).mpr hrow
  obtain ⟨v, -, hmds, hsd⟩ := exists_mds_isSelfDual_grsCode_of_subfield_ker hdeg
    (by simpa using heven) hα hw0 hker
  exact ⟨α, v, hα, by simpa using hmds, by simpa using hsd⟩

end SubfieldLocus

/-! ### Family 2: Zero plus `(n - 1)`-th roots of unity -/

section RootsAddZeroLocus

/-- Evaluation locus `(0, ζ^0, ζ^1, …, ζ^{m-1}) : Fin (m + 1) → F` built from `0` and the `m`
distinct powers of an element `ζ : Fˣ`. -/
def rootsAddZeroLocus {F : Type*} [Field F] {m : ℕ} (ζ : Fˣ) : Fin (m + 1) → F :=
  Fin.cases 0 fun j ↦ (ζ ^ (j : ℕ) : F)

/-- Defining formula for `rootsAddZeroLocus ζ` via `Fin.cases`. -/
theorem rootsAddZeroLocus_def {F : Type*} [Field F] {m : ℕ} (ζ : Fˣ) :
    rootsAddZeroLocus (m := m) ζ = Fin.cases 0 fun j ↦ (ζ ^ (j : ℕ) : F) := (rfl)

/-- At index `0`, `rootsAddZeroLocus ζ 0 = 0`. -/
@[simp]
theorem rootsAddZeroLocus_zero {F : Type*} [Field F] {m : ℕ} (ζ : Fˣ) :
    rootsAddZeroLocus (m := m) ζ 0 = 0 := (rfl)

/-- At index `j.succ`, `rootsAddZeroLocus ζ j.succ = ζ ^ (j : ℕ)`. -/
@[simp]
theorem rootsAddZeroLocus_succ {F : Type*} [Field F] {m : ℕ} (ζ : Fˣ) (j : Fin m) :
    rootsAddZeroLocus (m := m) ζ j.succ = (ζ ^ (j : ℕ) : F) := (rfl)

private lemma pow_injOn_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  have hsub : g ^ (b - a) = 1 := by
    apply mul_left_cancel (a := g ^ a)
    rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, h]
  have hdvd : orderOf g ∣ (b - a) := orderOf_dvd_iff_pow_eq_one.mpr hsub
  by_cases h0 : b - a = 0
  · omega
  · have hle : orderOf g ≤ b - a := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
    omega

/-- When `orderOf ζ = m`, `rootsAddZeroLocus ζ : Fin (m + 1) → F` is injective. -/
theorem injective_rootsAddZeroLocus {F : Type*} [Field F] {m : ℕ} {ζ : Fˣ}
    (hord : orderOf ζ = m) :
    Function.Injective (rootsAddZeroLocus (m := m) ζ) := by
  intro i₁ i₂
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁
  · refine Fin.cases (fun _ ↦ rfl) (fun j₂ h ↦ ?_) i₂
    rw [rootsAddZeroLocus_zero, rootsAddZeroLocus_succ] at h
    exact ((ζ ^ (j₂ : ℕ)).ne_zero h.symm).elim
  · refine Fin.cases (fun h ↦ ?_) (fun j₂ h ↦ ?_) i₂
    · rw [rootsAddZeroLocus_succ, rootsAddZeroLocus_zero] at h
      exact ((ζ ^ (j₁ : ℕ)).ne_zero h).elim
    · rw [rootsAddZeroLocus_succ, rootsAddZeroLocus_succ] at h
      have hu : ζ ^ (j₁ : ℕ) = ζ ^ (j₂ : ℕ) := Units.ext h
      have hinj := pow_injOn_lt_orderOf (by rw [hord]; exact j₁.isLt)
        (by rw [hord]; exact j₂.isLt) hu
      exact congrArg Fin.succ (Fin.ext hinj)

/-- For `1 ≤ m` and `orderOf ζ = m`, the explicit vector `(-m, 1, …, 1) : Fin (m + 1) → K` is a
nonzero right-kernel vector for `grsParityVandermonde (rootsAddZeroLocus ζ)` over `E`. -/
theorem subfield_ker_rootsAddZeroLocus {K E : Type*} [Field K] [Field E] [Algebra K E]
    {m : ℕ} (hm1 : 1 ≤ m) {ζ : Eˣ} (hord : orderOf ζ = m) :
    let w : Fin (m + 1) → K := Fin.cases (-(m : K)) (fun _ ↦ 1)
    w ≠ 0 ∧
      grsParityVandermonde (rootsAddZeroLocus (m := m) ζ) *ᵥ
        (fun i ↦ algebraMap K E (w i)) = 0 := by
  intro w
  refine ⟨Function.ne_iff.mpr ⟨(⟨0, hm1⟩ : Fin m).succ,
    fun h : w ((⟨0, hm1⟩ : Fin m).succ) = 0 ↦ one_ne_zero (by dsimp [w] at h; exact h)⟩,
    ?_⟩
  ext r
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hr_lt : (r : ℕ) < m := by
    have := r.isLt
    simp only [Fintype.card_fin] at this
    omega
  rw [Fin.sum_univ_succ]
  simp only [grsParityVandermonde_apply, rootsAddZeroLocus_zero, rootsAddZeroLocus_succ, w,
    Fin.cases_zero, Fin.cases_succ, map_neg, map_natCast, map_one, mul_one]
  rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hr_pos
  · simp [hr0]
  · rw [zero_pow hr_pos.ne', zero_mul, zero_add]
    set z : E := ((ζ ^ (r : ℕ) : Eˣ) : E)
    have hpow_comm :
        ∑ j : Fin m, ((ζ : E) ^ (j : ℕ)) ^ (r : ℕ) = ∑ k ∈ Finset.range m, z ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [z, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (j : ℕ)]
    rw [hpow_comm]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have hu1 : ζ ^ (r : ℕ) = 1 := Units.ext hz1
      have hdvd0 : orderOf ζ ∣ r.1 := orderOf_dvd_iff_pow_eq_one.mpr hu1
      rw [hord] at hdvd0
      have hle : m ≤ r.1 := Nat.le_of_dvd hr_pos hdvd0
      omega
    have hzm1 : z ^ m = 1 := by
      have hζm : ζ ^ orderOf ζ = 1 := pow_orderOf_eq_one ζ
      rw [hord] at hζm
      have hu1 : (ζ ^ (r : ℕ)) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
      simp only [z, ← Units.val_pow_eq_pow_val, hu1, Units.val_one]
    have hgeom : (z - 1) * ∑ k ∈ Finset.range m, z ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, hzm1, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne1)

/-- Over a quadratic finite field extension `E / K` (`Module.finrank K E = 2`), for `1 ≤ m` and
`orderOf ζ = m`, `grsParityVandermonde (rootsAddZeroLocus ζ)` is row-equivalent to its
`(Fintype.card K)`-th Frobenius power. -/
theorem areRowEquiv_frobPowMatrix_rootsAddZeroLocus
    {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
    (hdeg : Module.finrank K E = 2) {m : ℕ} (hm1 : 1 ≤ m) {ζ : Eˣ} (hord : orderOf ζ = m) :
    AreRowEquiv (grsParityVandermonde (rootsAddZeroLocus (m := m) ζ))
      (frobPowMatrix (Fintype.card K) (grsParityVandermonde (rootsAddZeroLocus (m := m) ζ))) := by
  have hα := injective_rootsAddZeroLocus hord
  obtain ⟨hw0, hker⟩ := subfield_ker_rootsAddZeroLocus (K := K) hm1 hord
  exact (exists_ne_zero_subfield_ker_iff_areRowEquiv_frobPowMatrix hdeg
    (linearIndependent_row_grsParityVandermonde hα)).mp ⟨_, hw0, hker⟩

/-- Family 2 (zero plus `(n - 1)`-th roots of unity): over a quadratic finite field extension
`E / K` (`Module.finrank K E = 2`), for every even `n ≥ 2` with `(n - 1) ∣ (Fintype.card E - 1)`,
there exist an injective locus `α : Fin n → E` and multipliers `v : Fin n → Eˣ` such that
`grsCode α v (n / 2)` is MDS and Euclidean self-dual. -/
theorem exists_mds_isSelfDual_grsCode_of_sub_one_dvd_card_sub_one
    {K E : Type*} [Field K] [Field E] [Fintype E] [Algebra K E] [DecidableEq E]
    (hdeg : Module.finrank K E = 2) {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n)
    (hdvd : (n - 1) ∣ (Fintype.card E - 1)) :
    ∃ (α : Fin n → E) (v : Fin n → Eˣ),
      Function.Injective α ∧ IsMDS (grsCode α v (n / 2)) ∧ (grsCode α v (n / 2)).IsSelfDual := by
  classical
  set m := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_g : orderOf g = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  set k := (Fintype.card E - 1) / m
  have hmk : m * k = Fintype.card E - 1 := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by
    have h1lt : 1 < Fintype.card E := Fintype.one_lt_card
    by_contra! hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_le_zero hk0
    rw [hk_eq, mul_zero] at hmk
    omega
  let ζ : Eˣ := g ^ k
  have hord_ζ : orderOf ζ = m := by
    rw [orderOf_pow g, hord_g, ← hmk, Nat.gcd_eq_right ⟨m, mul_comm m k⟩,
      Nat.mul_div_cancel _ hk_pos]
  have hα₀ := injective_rootsAddZeroLocus hord_ζ
  obtain ⟨hw0, hker⟩ := subfield_ker_rootsAddZeroLocus (K := K) hm1 hord_ζ
  have heven_m1 : Even (Fintype.card (Fin (m + 1))) := by
    rw [Fintype.card_fin, hmn]
    exact heven
  obtain ⟨v₀, -, _, hsd₀⟩ := exists_mds_isSelfDual_grsCode_of_subfield_ker hdeg
    heven_m1 hα₀ hw0 hker
  let e : Fin (m + 1) ≃ Fin n := finCongr hmn
  let α : Fin n → E := rootsAddZeroLocus ζ ∘ e.symm
  let v : Fin n → Eˣ := v₀ ∘ e.symm
  have hα : Function.Injective α := hα₀.comp e.symm.injective
  have hmap : grsCode α v (n / 2) =
      (grsCode (rootsAddZeroLocus ζ) v₀ (Fintype.card (Fin (m + 1)) / 2)).map
        (LinearEquiv.funCongrLeft E E e.symm).toLinearMap := by
    have hdiv : n / 2 = Fintype.card (Fin (m + 1)) / 2 := by rw [Fintype.card_fin, hmn]
    rw [hdiv]
    ext x
    rw [mem_grsCode, Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, hfx⟩
      refine ⟨fun i ↦ (v₀ i : E) * f.eval (rootsAddZeroLocus ζ i),
        mem_grsCode.mpr ⟨f, hf, fun _ ↦ rfl⟩, ?_⟩
      ext j
      exact hfx j
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨f, hf, hfy⟩ := mem_grsCode.mp hy
      exact ⟨f, hf, fun j ↦ hfy (e.symm j)⟩
  have hmds : IsMDS (grsCode α v (n / 2)) :=
    isMDS_grsCode hα v (by omega) (by rw [Fintype.card_fin]; exact Nat.div_le_self n 2)
  have hsd : (grsCode α v (n / 2)).IsSelfDual := by
    rw [hmap, isSelfDual_map_funCongrLeft_iff]
    exact hsd₀
  exact ⟨α, v, hα, hmds, hsd⟩

end RootsAddZeroLocus

/-! ### Family 3: Multiplicative–additive coset locus for `|K| ≡ 3 (mod 4)` -/

section CosetLocus

/-- When `Module.finrank K E = 2` and `Fintype.card K % 4 = 3`, there exists a nonzero element
`β : E` such that `IsSquare β`, `β ^ (Fintype.card K - 1) = -1`, `β ^ Fintype.card K = -β`, and
`β ∉ Set.range (algebraMap K E)`. -/
theorem exists_isSquare_pow_card_sub_one_eq_neg_one
    {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
    (hdeg : Module.finrank K E = 2) (hr4 : Fintype.card K % 4 = 3) :
    ∃ β : E, β ≠ 0 ∧ IsSquare β ∧ β ^ (Fintype.card K - 1) = -1 ∧
      β ^ Fintype.card K = -β ∧ β ∉ Set.range (algebraMap K E) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set r := Fintype.card K
  have hcard_E : Fintype.card E = r ^ 2 := PaperLib.FiniteField.card_eq_sq_of_finrank_eq_two hdeg
  have hr_ge3 : 3 ≤ r := by omega
  set u := (r + 1) / 4
  have hu_eq : 4 * u = r + 1 := by omega
  have hord_split : 2 * (2 * u * (r - 1)) = r ^ 2 - 1 := by
    zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by nlinarith]
    nlinarith
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_γ : orderOf γ = r ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_units, Nat.card_eq_fintype_card,
      hcard_E]
  let βu : Eˣ := γ ^ (2 * u)
  let β : E := (βu : E)
  have hsq : IsSquare β := ⟨((γ ^ u : Eˣ) : E), by
    change (γ ^ (2 * u) : Eˣ).val = _
    rw [two_mul, pow_add, Units.val_mul]⟩
  have hpow_sq : (βu ^ (r - 1)) ^ 2 = 1 := by
    dsimp [βu]
    rw [← pow_mul, ← pow_mul, show 2 * u * ((r - 1) * 2) = 2 * (2 * u * (r - 1)) by ring,
      hord_split, ← hord_γ, pow_orderOf_eq_one]
  have hpow_ne1 : βu ^ (r - 1) ≠ 1 := by
    intro h1
    have hdvd : (r ^ 2 - 1) ∣ 2 * u * (r - 1) := by
      rw [← hord_γ]
      exact orderOf_dvd_iff_pow_eq_one.mpr (by dsimp [βu] at h1; rwa [← pow_mul] at h1)
    have hpos : 0 < 2 * u * (r - 1) := Nat.mul_pos (by omega) (by omega)
    have hle : r ^ 2 - 1 ≤ 2 * u * (r - 1) := Nat.le_of_dvd hpos hdvd
    nlinarith
  have hchar2 : ringChar E ≠ 2 := by
    intro h2
    have hcharK_eq : ringChar K = ringChar E := by
      have : CharP E (ringChar K) :=
        charP_of_injective_algebraMap (algebraMap K E).injective (ringChar K)
      exact (ringChar.eq E (ringChar K)).symm
    have hK2 : ringChar K = 2 := hcharK_eq.trans h2
    obtain ⟨d, _, hd_eq⟩ := _root_.FiniteField.card K (ringChar K)
    rw [hK2] at hd_eq
    have hd_pos : 1 ≤ (d : ℕ) := d.pos
    have h2dvd : 2 ∣ r := ⟨2 ^ ((d : ℕ) - 1), by
      have : 2 ^ 1 * 2 ^ ((d : ℕ) - 1) = 2 ^ (d : ℕ) := by
        rw [← pow_add, Nat.add_sub_cancel' hd_pos]
      linarith⟩
    omega
  have hpow_val : β ^ (r - 1) = -1 := by
    have hsq_val : (β ^ (r - 1)) ^ 2 = 1 := by
      simp only [β, ← Units.val_pow_eq_pow_val, hpow_sq, Units.val_one]
    rcases sq_eq_one_iff.mp hsq_val with h1 | hm1
    · exact (hpow_ne1 (Units.ext h1)).elim
    · exact hm1
  have hpow_r : β ^ r = -β := by
    calc β ^ r = β ^ (r - 1 + 1) := by congr 1; omega
      _ = β ^ (r - 1) * β := pow_succ β (r - 1)
      _ = -1 * β := by rw [hpow_val]
      _ = -β := neg_one_mul β
  have hnot_mem : β ∉ Set.range (algebraMap K E) := by
    intro hmem
    have hfix := (PaperLib.FiniteField.mem_range_algebraMap_iff_pow_card_eq β).mp hmem
    rw [hpow_r] at hfix
    have h2β : (2 : E) * β = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr hfix.symm
    have h2_ne : (2 : E) ≠ 0 := Ring.two_ne_zero hchar2
    exact βu.ne_zero ((mul_eq_zero.mp h2β).resolve_left h2_ne)
  exact ⟨β, βu.ne_zero, hsq, hpow_val, hpow_r, hnot_mem⟩

/-- Multiplicative–additive coset evaluation map
`(ℓ, x) ↦ algebraMap K E (a ℓ) * β + algebraMap K E x` on `Fin m × K`. -/
def cosetGRSPoint {K E : Type*} [Field K] [Field E] [Algebra K E]
    {m : ℕ} (a : Fin m → K) (β : E) : Fin m × K → E :=
  fun p ↦ algebraMap K E (a p.1) * β + algebraMap K E p.2

/-- Defining formula `cosetGRSPoint a β p = a p.1 * β + p.2`. -/
theorem cosetGRSPoint_def {K E : Type*} [Field K] [Field E] [Algebra K E]
    {m : ℕ} (a : Fin m → K) (β : E) (p : Fin m × K) :
    cosetGRSPoint a β p = algebraMap K E (a p.1) * β + algebraMap K E p.2 := (rfl)

/-- Pair evaluation `cosetGRSPoint a β (ℓ, x) = a ℓ * β + x`. -/
@[simp]
theorem cosetGRSPoint_apply {K E : Type*} [Field K] [Field E] [Algebra K E]
    {m : ℕ} (a : Fin m → K) (β : E) (ℓ : Fin m) (x : K) :
    cosetGRSPoint a β (ℓ, x) = algebraMap K E (a ℓ) * β + algebraMap K E x := (rfl)

/-- When `a : Fin m → K` is injective and `β ∉ Set.range (algebraMap K E)`, `cosetGRSPoint a β` is
injective on `Fin m × K`. -/
theorem injective_cosetGRSPoint {K E : Type*} [Field K] [Field E] [Algebra K E]
    {m : ℕ} {a : Fin m → K} (ha : Function.Injective a)
    {β : E} (hβ : β ∉ Set.range (algebraMap K E)) :
    Function.Injective (cosetGRSPoint a β) := by
  rintro ⟨ℓ₁, x₁⟩ ⟨ℓ₂, x₂⟩ heq
  simp only [cosetGRSPoint_apply] at heq
  have hℓ : ℓ₁ = ℓ₂ := by
    by_contra hne
    have ha_ne : a ℓ₁ - a ℓ₂ ≠ 0 := sub_ne_zero.mpr (ha.ne hne)
    have hda_ne : algebraMap K E (a ℓ₁ - a ℓ₂) ≠ 0 :=
      (map_ne_zero (algebraMap K E)).mpr ha_ne
    have hrel : β * algebraMap K E (a ℓ₁ - a ℓ₂) = algebraMap K E (x₂ - x₁) := by
      simp only [map_sub]
      calc β * (algebraMap K E (a ℓ₁) - algebraMap K E (a ℓ₂))
          = (algebraMap K E (a ℓ₁) * β + algebraMap K E x₁) -
              (algebraMap K E (a ℓ₂) * β + algebraMap K E x₁) := by ring
        _ = (algebraMap K E (a ℓ₂) * β + algebraMap K E x₂) -
              (algebraMap K E (a ℓ₂) * β + algebraMap K E x₁) := by rw [heq]
        _ = algebraMap K E x₂ - algebraMap K E x₁ := by ring
    apply hβ
    refine ⟨(x₂ - x₁) / (a ℓ₁ - a ℓ₂), ?_⟩
    rw [map_div₀]
    exact ((eq_div_iff hda_ne).mpr hrel).symm
  subst hℓ
  have hx : algebraMap K E x₁ = algebraMap K E x₂ := add_left_cancel heq
  exact Prod.ext rfl ((algebraMap K E).injective hx)

private theorem prod_sub_subfield_eq {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {z : E} :
    ∏ y : K, (z - algebraMap K E y) = z ^ Fintype.card K - z := by
  classical
  have hr1 : 1 < Fintype.card K := Fintype.one_lt_card
  let P : E[X] := ∏ y : K, (X - C (algebraMap K E y))
  let Q : E[X] := X ^ Fintype.card K - X
  have hmonP : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hmonQ : Q.Monic := monic_X_pow_sub (by simpa using hr1)
  have hdegP : P.natDegree = Fintype.card K := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  have hdegQ : Q.natDegree = Fintype.card K := Polynomial.natDegree_X_pow_sub_X hr1
  have hPQ : P = Q := by
    by_contra hne
    set D : E[X] := P - Q
    have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
    have hDdeg : D.natDegree < Fintype.card K := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hD0).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · have hcP : P.coeff (Fintype.card K) = 1 := by rw [← hdegP]; exact hmonP.leadingCoeff
        have hcQ : Q.coeff (Fintype.card K) = 1 := by rw [← hdegQ]; exact hmonQ.leadingCoeff
        rw [hcP, hcQ, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegP ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdegQ ▸ hgt), sub_self]
    let S : Finset E := Finset.univ.image (algebraMap K E)
    have hS_sub : S ⊆ D.roots.toFinset := by
      intro w hw
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot.def, eval_sub]
      have hPy : P.eval (algebraMap K E y) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
      have hQy : Q.eval (algebraMap K E y) = 0 := by
        simp [Q, ← map_pow, _root_.FiniteField.pow_card]
      rw [hPy, hQy, sub_self]
    have hcard_S : S.card = Fintype.card K := by
      rw [Finset.card_image_of_injective _ (algebraMap K E).injective, Finset.card_univ]
    have hle : Fintype.card K ≤ D.natDegree := by
      calc Fintype.card K = S.card := hcard_S.symm
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ D.roots.card := Multiset.toFinset_card_le _
        _ ≤ D.natDegree := Polynomial.card_roots' D
    exact hDdeg.not_ge hle
  have hev := congrArg (Polynomial.eval z) hPQ
  simpa [P, Q, Polynomial.eval_prod] using hev

private theorem prod_erase_eq_prod_ite {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (a₀ : α) (f : α → M) :
    ∏ z ∈ Finset.univ.erase a₀, f z = ∏ z : α, if z = a₀ then 1 else f z := by
  rw [← Finset.mul_prod_erase Finset.univ (fun z ↦ if z = a₀ then (1 : M) else f z)
    (Finset.mem_univ a₀), ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun z hz ↦ (ite_eq_right (Finset.mem_erase.mp hz).1).symm

/-- Explicit nodal difference-product formula on `cosetGRSPoint a β`: when
`β ^ Fintype.card K = -β`, for every `(ℓ, x) : Fin m × K`,
`∏ p ∈ Finset.univ.erase (ℓ, x), (cosetGRSPoint a β (ℓ, x) - cosetGRSPoint a β p)` equals
`(∏ y ∈ Finset.univ.erase 0, algebraMap K E y) * ∏ j ∈ Finset.univ.erase ℓ,
(-2 * algebraMap K E (a ℓ - a j) * β)`. -/
theorem prod_sub_cosetGRSPoint_eq {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Algebra K E] {m : ℕ} (a : Fin m → K) {β : E}
    (hβr : β ^ Fintype.card K = -β) (ℓ : Fin m) (x : K) :
    ∏ p ∈ Finset.univ.erase (ℓ, x), (cosetGRSPoint a β (ℓ, x) - cosetGRSPoint a β p) =
      (∏ y ∈ Finset.univ.erase (0 : K), algebraMap K E y) *
        ∏ j ∈ Finset.univ.erase ℓ, (-2 * algebraMap K E (a ℓ - a j) * β) := by
  let g : Fin m × K → E := fun p ↦ cosetGRSPoint a β (ℓ, x) - cosetGRSPoint a β p
  change ∏ p ∈ Finset.univ.erase (ℓ, x), g p = _
  rw [prod_erase_eq_prod_ite (ℓ, x) g, Fintype.prod_prod_type,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
  congr 1
  · have hsame : (∏ y : K, if (ℓ, y) = (ℓ, x) then (1 : E) else g (ℓ, y)) =
        ∏ y ∈ Finset.univ.erase x, algebraMap K E (x - y) := by
      rw [prod_erase_eq_prod_ite x]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      by_cases hy : y = x
      · subst hy; simp
      · simp only [Prod.mk.injEq, true_and, ite_eq_right hy, g, cosetGRSPoint_apply]
        rw [map_sub]; ring
    rw [hsame]
    refine Finset.prod_bij (fun y _ ↦ x - y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ sub_right_injective h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase] at hy ⊢
      exact ⟨sub_ne_zero.mpr (Ne.symm hy.1), Finset.mem_univ _⟩
    · refine ⟨x - z, ?_, by ring⟩
      rw [Finset.mem_erase] at hz ⊢
      exact ⟨fun h ↦ hz.1 (sub_eq_self.mp h), Finset.mem_univ _⟩
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    have hdiff : (∏ y : K, if (j, y) = (ℓ, x) then (1 : E) else g (j, y)) =
        ∏ y : K, g (j, y) := by
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      exact ite_eq_right fun h ↦ hj_ne (Prod.mk.inj h).1
    rw [hdiff]
    set δ : E := algebraMap K E (a ℓ - a j) * β
    have hshift : ∏ y : K, g (j, y) = ∏ z : K, (δ - algebraMap K E z) := by
      have hterm : ∀ y : K, g (j, y) = δ - algebraMap K E (y - x) := by
        intro y
        simp only [g, cosetGRSPoint_apply, δ, map_sub]
        ring
      simp_rw [hterm]
      exact Equiv.prod_comp (Equiv.subRight x) fun z ↦ δ - algebraMap K E z
    rw [hshift, prod_sub_subfield_eq]
    have hδr : δ ^ Fintype.card K = -δ := by
      rw [mul_pow, ← map_pow, _root_.FiniteField.pow_card, hβr, mul_neg]
    rw [hδr]
    dsimp [δ]
    ring

/-- Family 3 (multiplicative–additive coset locus): over a quadratic finite field extension `E / K`
(`Module.finrank K E = 2`) with `Fintype.card K % 4 = 3`, for every `1 ≤ t` with
`2 * t ≤ Fintype.card K - 1`, there exists an MDS Euclidean self-dual GRS code of block length
`2 * t * Fintype.card K` on `Fin (2 * t * Fintype.card K)`. -/
theorem exists_mds_isSelfDual_grsCode_two_mul_card_subfield
    {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E] [DecidableEq E]
    (hdeg : Module.finrank K E = 2) (hr4 : Fintype.card K % 4 = 3)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_le : 2 * t ≤ Fintype.card K - 1) :
    ∃ (α : Fin (2 * t * Fintype.card K) → E) (v : Fin (2 * t * Fintype.card K) → Eˣ),
      Function.Injective α ∧
        IsMDS (grsCode α v (t * Fintype.card K)) ∧
        (grsCode α v (t * Fintype.card K)).IsSelfDual := by
  classical
  obtain ⟨β, _, hβ_sq, _, hβr, hβ_not⟩ := exists_isSquare_pow_card_sub_one_eq_neg_one hdeg hr4
  have hleK : 2 * t ≤ Fintype.card K := by omega
  let a : Fin (2 * t) → K :=
    (Fin.castLEEmb hleK).trans (Fintype.equivFin K).symm.toEmbedding
  have ha : Function.Injective a := EmbeddingLike.injective _
  let eIdx : Fin (2 * t * Fintype.card K) ≃ Fin (2 * t) × K :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  let α₀ : Fin (2 * t) × K → E := cosetGRSPoint a β
  have hα₀ : Function.Injective α₀ := injective_cosetGRSPoint ha hβ_not
  let α : Fin (2 * t * Fintype.card K) → E := α₀ ∘ eIdx
  have hα : Function.Injective α := hα₀.comp eIdx.injective
  have hnodal_sq : ∀ i : Fin (2 * t * Fintype.card K), IsSquare (grsNodalUnit hα i : E) := by
    intro i
    have hprod_eq :
        ∏ j ∈ Finset.univ.erase i, (α i - α j) =
          ∏ p ∈ Finset.univ.erase (eIdx i), (α₀ (eIdx i) - α₀ p) := by
      refine Finset.prod_bij (fun j _ ↦ eIdx j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ eIdx.injective h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_erase] at hj ⊢
        exact ⟨eIdx.injective.ne hj.1, Finset.mem_univ _⟩
      · refine ⟨eIdx.symm p, ?_, eIdx.apply_symm_apply p⟩
        rw [Finset.mem_erase] at hp ⊢
        exact ⟨fun h ↦ hp.1 (by rw [← h, eIdx.apply_symm_apply]), Finset.mem_univ _⟩
    have hinv_eq : (grsNodalUnit hα i : E) = (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ := by
      rw [coe_grsNodalUnit, Finset.prod_inv_distrib]
    rw [hinv_eq, hprod_eq]
    set ℓ := (eIdx i).1
    set x := (eIdx i).2
    have hcos := prod_sub_cosetGRSPoint_eq a hβr ℓ x
    have herase_card : (Finset.univ.erase ℓ).card = 2 * t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
    have hfactor :
        ∏ j ∈ Finset.univ.erase ℓ, (-2 * algebraMap K E (a ℓ - a j) * β) =
          algebraMap K E (∏ j ∈ Finset.univ.erase ℓ, (-2 * (a ℓ - a j))) *
            β ^ (2 * t - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, herase_card, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_neg, map_ofNat]
    have hK_prod :
        ∏ y ∈ Finset.univ.erase (0 : K), algebraMap K E y =
          algebraMap K E (∏ y ∈ Finset.univ.erase (0 : K), y) :=
      (map_prod (algebraMap K E) _ _).symm
    have hsq_denom : IsSquare (∏ p ∈ Finset.univ.erase (eIdx i), (α₀ (eIdx i) - α₀ p)) := by
      change IsSquare
        (∏ p ∈ Finset.univ.erase (ℓ, x), (cosetGRSPoint a β (ℓ, x) - cosetGRSPoint a β p))
      rw [hcos, hK_prod, hfactor, ← mul_assoc, ← map_mul]
      exact (_root_.FiniteField.isSquare_algebraMap_of_two_dvd_finrank ⟨1, by omega⟩ _).mul
        (hβ_sq.pow (2 * t - 1))
    exact hsq_denom.inv
  have : Nonempty (Fin (2 * t * Fintype.card K)) :=
    ⟨⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩⟩
  have heven_n : Even (Fintype.card (Fin (2 * t * Fintype.card K))) := by
    rw [Fintype.card_fin]
    exact ⟨t * Fintype.card K, by ring⟩
  obtain ⟨v, hsd⟩ := (exists_isSelfDual_grsCode_half_iff_exists_isSquare heven_n hα).mpr
    ⟨1, fun i ↦ by simpa using hnodal_sq i⟩
  have hdiv : Fintype.card (Fin (2 * t * Fintype.card K)) / 2 = t * Fintype.card K := by
    rw [Fintype.card_fin, mul_assoc 2 t]
    exact Nat.mul_div_cancel_left _ two_pos
  rw [hdiv] at hsd
  have hmds : IsMDS (grsCode α v (t * Fintype.card K)) :=
    isMDS_grsCode hα v (Nat.mul_pos ht1 Fintype.card_pos) (by rw [Fintype.card_fin]; nlinarith)
  exact ⟨α, v, hα, hmds, hsd⟩

end CosetLocus

/-! ### Concrete `[Nontrivial]` witness over `GaloisField 11 2` (`𝔽_{121} / 𝔽_{11}`) -/

section ConcreteWitness

local instance instFactPrimeElevenLoci : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Non-vacuity witness: over `GaloisField 11 2` (`𝔽_{121} = 𝔽_{11^2}` with `11 ≡ 3 (mod 4)`), all
three quadratic-extension constructions simultaneously produce MDS Euclidean self-dual GRS codes at
genuinely distinct even lengths `4` (`4 ≤ 11`), `16` (`15 ∣ 120` with `16 > 11`), and
`22 = 2 · 1 · 11` (`t = 1 ≤ (11 - 1) / 2` with `22 > 11` and `21 ∤ 120`). -/
private theorem exists_mds_isSelfDual_grsCode_galoisField_eleven_two :
    let _ := Classical.decEq (GaloisField 11 2)
    (∃ (α : Fin 4 → GaloisField 11 2) (v : Fin 4 → (GaloisField 11 2)ˣ),
      Function.Injective α ∧ IsMDS (grsCode α v 2) ∧ (grsCode α v 2).IsSelfDual) ∧
    (∃ (α : Fin 16 → GaloisField 11 2) (v : Fin 16 → (GaloisField 11 2)ˣ),
      Function.Injective α ∧ IsMDS (grsCode α v 8) ∧ (grsCode α v 8).IsSelfDual) ∧
    (∃ (α : Fin 22 → GaloisField 11 2) (v : Fin 22 → (GaloisField 11 2)ˣ),
      Function.Injective α ∧ IsMDS (grsCode α v 11) ∧ (grsCode α v 11).IsSelfDual) := by
  classical
  let _ : Fintype (GaloisField 11 2) := Fintype.ofFinite (GaloisField 11 2)
  have hdeg : Module.finrank (ZMod 11) (GaloisField 11 2) = 2 := GaloisField.finrank 11 (by decide)
  have hcardK : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hcardE : Fintype.card (GaloisField 11 2) = 121 := by
    simpa using GaloisField.card 11 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa using exists_mds_isSelfDual_grsCode_of_le_card_subfield (K := ZMod 11) hdeg
      (n := 4) (by decide) (by decide) (by rw [hcardK]; decide)
  · simpa using exists_mds_isSelfDual_grsCode_of_sub_one_dvd_card_sub_one (K := ZMod 11) hdeg
      (n := 16) (by decide) (by decide) (by rw [hcardE]; decide)
  · have h22 := exists_mds_isSelfDual_grsCode_two_mul_card_subfield (K := ZMod 11) hdeg
      (by rw [hcardK]) (t := 1) (by decide) (by rw [hcardK]; decide)
    rw [hcardK] at h22
    exact h22

end ConcreteWitness

end PaperLib.Coding
