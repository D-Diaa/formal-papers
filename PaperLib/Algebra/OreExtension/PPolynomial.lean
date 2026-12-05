module

public import PaperLib.Algebra.OreExtension.Separable
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Multiplicity

/-!
# Characteristic-`p` Derivation-Type Ore Extensions and `p`-Polynomials

Over an arbitrary unital ring `B` of prime characteristic `p` with an ordinary derivation
`D : RightSigmaDerivation (RingEquiv.refl B)`, this module develops monic `p`-polynomials
`pPoly D p e b = X ^ (p ^ e) + ∑_{j < e} X ^ (p ^ j) * C (b (j + 1)) + C (b 0)` in
`RightOreExtension (RingEquiv.refl B) D`:

1. Right-coefficient API, degree `p ^ e`, and unconditional monicity of `pPoly D p e b`.
2. Prime-power right-Leibniz identity `C α * X ^ (p ^ k) = X ^ (p ^ k) * C α + C (D^[p ^ k] α)`
   and Ikehata's Corollary 1.7 characterizing `pPoly D p e b ∈ B[X; D]_{(0)}` (implying centrality).
3. Induced derivation `tildeDer`, fixed subring `derFixedCentralizerSubring` (`= center`), and
   `(V^{\tilde{D}}, V^{\tilde{D}})`-bilinear differential trace `derTrace` with
   `τ ∘ \tilde{D} = \tilde{D} ∘ τ = 0` on `V_A(B)`.
4. Binomial derivation power rule `der_gen_pow_eq_sum` and `liftDer` evaluation on `pPoly`.
5. Hockey-stick / Lucas Horner identity `∑_{k < p ^ e} hornerElem f k * h * gen f ^ k = derTrace h`
   and Ikehata--Miyashita separability (`IsSeparable (baseHom f) ↔ ∃ h ∈ V_A(B), derTrace h = 1`).
6. Concrete nontrivial witness `X ^ 2 + X` over `ZMod 2`.

## Main declarations

- `pPoly`, `rightCoeff_pPoly_{zero,prime_pow_lt,top,one_of_pos,eq_zero}`, `natDegree_pPoly_le`,
  `natDegree_pPoly`, `monic_pPoly`
- `C_mul_X_pow_prime_pow`, `isTwoSidedMonic_pPoly_iff`, `pPoly_mem_center_of_isTwoSidedMonic`
- `tildeDer`, `tildeDer_{apply,mul,gen,baseHom,gen_pow_mul_baseHom}`,
  `mul_gen_pow_eq_sum_iterate_tildeDer`, `tildeDer_mem_centralizerSubring`,
  `derFixedCentralizerSubring`, `derFixedCentralizerSubring_eq_center`
- `derTrace`, `derTrace_mem_centralizerSubring`, `tildeDer_derTrace_eq_zero`,
  `derTrace_mem_derFixedCentralizerSubring`, `derTrace_tildeDer_eq_zero`,
  `derTrace_mul_left`, `derTrace_mul_right`, `derTrace_of_tildeDer_eq_zero`
- `der_gen_pow_eq_sum`, `liftDer_X_pow_eq_sum`, `liftDer_pPoly_eq_derTrace`
- `sum_hornerElem_mul_gen_pow_eq_derTrace`, `isSeparable_pPoly_iff_exists_derTrace_eq_one`
- `isTwoSidedMonic_and_isSeparable_X_sq_add_X_zmodTwo`
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. `p`-polynomials and right-coefficient API -/

section PPolyDef

variable {B : Type*} [Ring B] [Algebra ℤ B]

/-- The monic `p`-polynomial
`X ^ (p ^ e) + ∑ j ∈ Finset.range e, X ^ (p ^ j) * C (b (j + 1)) + C (b 0)` in
`RightOreExtension (RingEquiv.refl B) D`. -/
def pPoly (D : RightSigmaDerivation (RingEquiv.refl B)) (p e : ℕ) (b : ℕ → B) :
    RightOreExtension (RingEquiv.refl B) D :=
  X ^ (p ^ e) + (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (b (j + 1))) + C (b 0)

theorem pPoly_def (D : RightSigmaDerivation (RingEquiv.refl B)) (p e : ℕ) (b : ℕ → B) :
    pPoly D p e b =
      X ^ (p ^ e) + (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (b (j + 1))) + C (b 0) := rfl

private theorem pow_injective_of_one_lt {p : ℕ} (hp : 1 < p) :
    Function.Injective (fun j : ℕ ↦ p ^ j) := fun a b h ↦ by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_right hp hab))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right hp hba))

private theorem natDegree_finsetSum_lt_aux {D : RightSigmaDerivation (RingEquiv.refl B)}
    {ι : Type*} {s : Finset ι} {g : ι → RightOreExtension (RingEquiv.refl B) D} {m : ℕ}
    (hm : 0 < m) (h : ∀ i ∈ s, (g i).natDegree < m) : (∑ i ∈ s, g i).natDegree < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Constant right coefficient of `pPoly D p e b` for `1 < p`. -/
@[simp, grind =] theorem rightCoeff_pPoly_zero {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) : rightCoeff (pPoly D p e b) 0 = b 0 := by
  have hpos : ∀ k : ℕ, p ^ k ≠ 0 := fun k ↦ Nat.ne_of_gt (pow_pos (by omega) k)
  rw [pPoly_def, rightCoeff_add, rightCoeff_add, rightCoeff_X_pow, rightCoeff_finsetSum,
    rightCoeff_C]
  simp only [hpos, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_zero (fun j _ ↦ by rw [rightCoeff_X_pow_mul_C]; simp only [hpos j, ↓reduceIte]),
    zero_add]

/-- The `p ^ j`-th right coefficient of `pPoly D p e b` is `b (j + 1)` for `j < e` and `1 < p`. -/
@[simp, grind =] theorem rightCoeff_pPoly_prime_pow_lt
    {D : RightSigmaDerivation (RingEquiv.refl B)} {p : ℕ} (hp : 1 < p) {e j : ℕ} (hj : j < e)
    (b : ℕ → B) : rightCoeff (pPoly D p e b) (p ^ j) = b (j + 1) := by
  have hpos : 0 < p ^ j := pow_pos (by omega) j
  have hne : p ^ e ≠ p ^ j := fun h ↦ absurd (pow_injective_of_one_lt hp h) (by omega)
  rw [pPoly_def, rightCoeff_add, rightCoeff_add, rightCoeff_X_pow, rightCoeff_finsetSum,
    rightCoeff_C]
  simp only [hne, Nat.ne_of_lt hpos, ↓reduceIte, zero_add, add_zero]
  rw [Finset.sum_eq_single j
    (fun k _ hkj ↦ by
      rw [rightCoeff_X_pow_mul_C]
      simp only [show p ^ k ≠ p ^ j from fun h ↦ hkj (pow_injective_of_one_lt hp h), ↓reduceIte])
    (fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem), rightCoeff_X_pow_mul_C]
  simp only [↓reduceIte]

/-- Top right coefficient of `pPoly D p e b` at `p ^ e` is `1` for `1 < p`. -/
@[simp, grind =] theorem rightCoeff_pPoly_top {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) : rightCoeff (pPoly D p e b) (p ^ e) = 1 := by
  have hpos : 0 < p ^ e := pow_pos (by omega) e
  rw [pPoly_def, rightCoeff_add, rightCoeff_add, rightCoeff_X_pow, rightCoeff_finsetSum,
    rightCoeff_C]
  simp only [Nat.ne_of_lt hpos, ↓reduceIte, add_zero]
  rw [Finset.sum_eq_zero (fun j hj ↦ by
    have hlt : j < e := Finset.mem_range.mp hj
    rw [rightCoeff_X_pow_mul_C]
    simp only [show p ^ j ≠ p ^ e from fun h ↦ absurd (pow_injective_of_one_lt hp h) (by omega),
      ↓reduceIte]), add_zero]

/-- The degree-`1` right coefficient of `pPoly D p e b` is `b 1` when `0 < e` and `1 < p`. -/
theorem rightCoeff_pPoly_one_of_pos {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) {e : ℕ} (he : 0 < e) (b : ℕ → B) :
    rightCoeff (pPoly D p e b) 1 = b 1 := by
  simpa using rightCoeff_pPoly_prime_pow_lt (D := D) hp he b

/-- All right coefficients of `pPoly D p e b` outside `{0} ∪ {p ^ j | j ≤ e}` vanish. -/
theorem rightCoeff_pPoly_eq_zero {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p e n : ℕ} (b : ℕ → B) (hn0 : n ≠ 0) (hnp : ∀ j ≤ e, n ≠ p ^ j) :
    rightCoeff (pPoly D p e b) n = 0 := by
  rw [pPoly_def, rightCoeff_add, rightCoeff_add, rightCoeff_X_pow, rightCoeff_finsetSum,
    rightCoeff_C]
  simp only [Ne.symm (hnp e le_rfl), Ne.symm hn0, ↓reduceIte, zero_add, add_zero]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [rightCoeff_X_pow_mul_C]
    simp only [Ne.symm (hnp j (Nat.le_of_lt (Finset.mem_range.mp hj))), ↓reduceIte]

/-- Degree upper bound `(pPoly D p e b).natDegree ≤ p ^ e` for `1 < p`. -/
theorem natDegree_pPoly_le {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) : (pPoly D p e b).natDegree ≤ p ^ e := by
  have hsum : (∑ j ∈ Finset.range e,
      (X : RightOreExtension (RingEquiv.refl B) D) ^ (p ^ j) * C (b (j + 1))).natDegree < p ^ e :=
    natDegree_finsetSum_lt_aux (pow_pos (by omega) e) fun j hj ↦
      (natDegree_X_pow_mul_C_le _ _).trans_lt (Nat.pow_lt_pow_right hp (Finset.mem_range.mp hj))
  have htop : ((X : RightOreExtension (RingEquiv.refl B) D) ^ (p ^ e)).natDegree ≤ p ^ e := by
    simpa [C_one, mul_one] using natDegree_X_pow_mul_C_le (σ := leftTwist (RingEquiv.refl B))
      (δ := D.toLeftSigmaDerivation) (p ^ e) (1 : B)
  rw [pPoly_def]
  exact (natDegree_add_le _ _).trans <| max_le ((natDegree_add_le _ _).trans <| max_le htop hsum.le)
    (by rw [natDegree_C]; exact Nat.zero_le _)

/-- The `p ^ e`-th left coefficient of `pPoly D p e b` is `1` for `1 < p`. -/
theorem coeff_pPoly_top {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) : coeff (pPoly D p e b) (p ^ e) = 1 := by
  have h := coeff_eq_iterate_symm_rightCoeff_of_natDegree_le (p := pPoly D p e b)
    (natDegree_pPoly_le hp e b)
  rw [rightCoeff_pPoly_top hp e b] at h; simpa using h

/-- Over a nontrivial ring, `(pPoly D p e b).natDegree = p ^ e` for `1 < p`. -/
@[simp, grind =] theorem natDegree_pPoly [Nontrivial B]
    {D : RightSigmaDerivation (RingEquiv.refl B)} {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) :
    (pPoly D p e b).natDegree = p ^ e :=
  le_antisymm (natDegree_pPoly_le hp e b)
    (le_natDegree_of_ne_zero (by rw [coeff_pPoly_top hp e b]; exact one_ne_zero))

/-- Every `p`-polynomial `pPoly D p e b` (`1 < p`) is unconditionally monic. -/
theorem monic_pPoly {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} (hp : 1 < p) (e : ℕ) (b : ℕ → B) : (pPoly D p e b).Monic := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · rw [monic_iff]; exact Subsingleton.elim _ _
  · rw [monic_iff, leadingCoeff_def, natDegree_pPoly hp e b, coeff_pPoly_top hp e b]

end PPolyDef

/-! ### 2. Prime-power right-Leibniz identity and Ikehata's Corollary 1.7 -/

section IkehataCor17

variable {B : Type*} [Ring B]

/-- In any ring receiving a unital homomorphism from a characteristic-`p` ring `B`, multiples of
`p` annihilate every element. -/
theorem nsmul_eq_zero_of_charP_of_dvd {R : Type*} [Ring R] (φ : B →+* R) {p m : ℕ} [CharP B p]
    (hm : p ∣ m) (x : R) : m • x = 0 := by
  rcases hm with ⟨k, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_mul, show (p : R) = 0 by rw [← map_natCast φ, CharP.cast_eq_zero,
    map_zero], zero_mul, zero_mul]

variable [Algebra ℤ B]

/-- **Prime-power right-Leibniz identity**: in characteristic `p`,
`C α * X ^ (p ^ k) = X ^ (p ^ k) * C α + C (D^[p ^ k] α)`. -/
theorem C_mul_X_pow_prime_pow {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (k : ℕ) (α : B) :
    (C α : RightOreExtension (RingEquiv.refl B) D) * X ^ (p ^ k) =
      X ^ (p ^ k) * C α + C ((D : B → B)^[p ^ k] α) := by
  rw [RightOreExtension.C_mul_X_pow_id, Finset.sum_range_succ, Nat.choose_self, one_nsmul,
    Nat.sub_self, Function.iterate_zero_apply]
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  rw [show Finset.range (p ^ k) = insert 0 (Finset.Ico 1 (p ^ k)) by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Nat.choose_zero_right, one_nsmul, pow_zero, one_mul, Nat.sub_zero,
    Finset.sum_eq_zero (fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      exact nsmul_eq_zero_of_charP_of_dvd (CRingHom (σ := leftTwist (RingEquiv.refl B))
        (δ := D.toLeftSigmaDerivation)) (hp.dvd_choose_pow (by omega) (by omega)) _),
    add_zero, add_comm]

private theorem natDegree_monic_mul_eq_add {D : RightSigmaDerivation (RingEquiv.refl B)}
    {f q : RightOreExtension (RingEquiv.refl B) D} (hf : f.Monic) (hq : q ≠ 0) :
    (f * q).natDegree = f.natDegree + q.natDegree := by
  refine le_antisymm (natDegree_mul_le f q) (le_natDegree_of_ne_zero ?_)
  rw [coeff_mul_degree_add_degree, monic_iff.mp hf, one_mul]
  have hid : ((leftTwist (RingEquiv.refl B) : B → B)^[f.natDegree]) q.leadingCoeff =
      q.leadingCoeff := by
    induction f.natDegree with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [hid]; exact fun h0 ↦ hq (leadingCoeff_eq_zero.mp h0)

private theorem C_mul_pPoly_eq {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B) (α : B) :
    (C α : RightOreExtension (RingEquiv.refl B) D) * pPoly D p e b =
      X ^ (p ^ e) * C α + (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (α * b (j + 1))) +
        C ((D : B → B)^[p ^ e] α +
          (∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] α * b (j + 1)) + α * b 0) := by
  rw [pPoly_def, mul_add, mul_add, C_mul_X_pow_prime_pow hp e α, Finset.mul_sum, ← C_mul]
  have hsum : ∑ j ∈ Finset.range e,
      (C α : RightOreExtension (RingEquiv.refl B) D) * (X ^ (p ^ j) * C (b (j + 1))) =
      (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (α * b (j + 1))) +
        C (∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] α * b (j + 1)) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, C_mul_X_pow_prime_pow hp j α, add_mul, mul_assoc, ← C_mul, ← C_mul]
  rw [hsum, map_add, map_add]; abel

private theorem pPoly_mul_C_eq {D : RightSigmaDerivation (RingEquiv.refl B)}
    (p e : ℕ) (b : ℕ → B) (α : B) :
    pPoly D p e b * C α =
      X ^ (p ^ e) * C α + (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (b (j + 1) * α)) +
        C (b 0 * α) := by
  rw [pPoly_def, add_mul, add_mul, Finset.sum_mul, ← C_mul]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← C_mul]

private theorem pPoly_mul_X_sub_X_mul_pPoly {D : RightSigmaDerivation (RingEquiv.refl B)}
    (p e : ℕ) (b : ℕ → B) :
    pPoly D p e b * X - X * pPoly D p e b =
      (∑ j ∈ Finset.range e,
        (X : RightOreExtension (RingEquiv.refl B) D) ^ (p ^ j) * C (D (b (j + 1)))) +
        C (D (b 0)) := by
  rw [pPoly_def, add_mul, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum,
    RightOreExtension.C_mul_X_id, ← pow_succ, ← pow_succ']
  have hsum : ∑ j ∈ Finset.range e,
      ((X : RightOreExtension (RingEquiv.refl B) D) ^ (p ^ j) * C (b (j + 1))) * X =
      (∑ j ∈ Finset.range e, X * (X ^ (p ^ j) * C (b (j + 1)))) +
        ∑ j ∈ Finset.range e, X ^ (p ^ j) * C (D (b (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_assoc, RightOreExtension.C_mul_X_id, mul_add, ← mul_assoc, ← pow_succ, pow_succ',
        mul_assoc]
  rw [hsum]; abel

private theorem pPoly_comm_generators {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hDb0 : D (b 0) = 0)
    (hb : ∀ j < e, b (j + 1) ∈ Subring.center B ∧ D (b (j + 1)) = 0)
    (hcomm : ∀ α : B, (D : B → B)^[p ^ e] α +
      ∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] α * b (j + 1) = b 0 * α - α * b 0) :
    (∀ α : B, (C α : RightOreExtension (RingEquiv.refl B) D) * pPoly D p e b =
        pPoly D p e b * C α) ∧
      pPoly D p e b * X = X * pPoly D p e b := by
  refine ⟨fun α ↦ ?_, sub_eq_zero.mp ?_⟩
  · rw [C_mul_pPoly_eq hp e b α, pPoly_mul_C_eq p e b α, hcomm α, sub_add_cancel]
    congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Subring.mem_center_iff.mp (hb j (Finset.mem_range.mp hj)).1 α]
  · rw [pPoly_mul_X_sub_X_mul_pPoly, hDb0, map_zero, add_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [(hb j (Finset.mem_range.mp hj)).2, map_zero, mul_zero]

/-- In prime characteristic `p`, `pPoly D p e b` lies in `B[X; D]_{(0)}` if and only if
`D (b 0) = 0`, each `b (j + 1)` (`j < e`) lies in `Z(B) ∩ ker D`, and
`D^[p ^ e] α + ∑_{j < e} D^[p ^ j] α * b (j + 1) = b 0 * α - α * b 0` for all `α : B`. -/
theorem isTwoSidedMonic_pPoly_iff {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B) :
    IsTwoSidedMonic (pPoly D p e b) ↔
      D (b 0) = 0 ∧
        (∀ j < e, b (j + 1) ∈ Subring.center B ∧ D (b (j + 1)) = 0) ∧
        (∀ α : B, (D : B → B)^[p ^ e] α +
          ∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] α * b (j + 1) = b 0 * α - α * b 0) := by
  let f := pPoly D p e b
  constructor
  · intro hf
    rcases subsingleton_or_nontrivial B with hsub | hnt
    · exact ⟨Subsingleton.elim _ _, fun _ _ ↦
        ⟨Subring.mem_center_iff.mpr fun _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    have hdeg : f.natDegree = p ^ e := natDegree_pPoly hp.one_lt e b
    have hpos : ∀ k : ℕ, p ^ k ≠ 0 := fun k ↦ Nat.ne_of_gt (pow_pos hp.pos k)
    have hCf : ∀ α : B, (C α : RightOreExtension (RingEquiv.refl B) D) * f = f * C α := fun α ↦ by
      obtain ⟨q, hq⟩ := (hf.2 (C α)).1
      suffices q = C α by rw [hq, this]
      by_cases hq0 : q = 0
      · subst hq0; rw [mul_zero] at hq
        have htop := congrArg (fun r ↦ rightCoeff r (p ^ e)) hq
        rw [rightCoeff_C_mul_of_natDegree_le α (le_of_eq hdeg),
          rightCoeff_pPoly_top hp.one_lt e b, rightCoeff_zero] at htop
        have hα0 : α = 0 := by simpa using htop
        simp [hα0]
      · have hdeg_le : (f * q).natDegree ≤ f.natDegree := by
          rw [← hq]; exact (natDegree_mul_le (C α) f).trans (by rw [natDegree_C, zero_add])
        rw [natDegree_monic_mul_eq_add hf.monic hq0] at hdeg_le
        have hqdeg : q.natDegree = 0 := by
          have := hdeg_le; dsimp only [f] at this; omega
        have hqC : q = C (coeff q 0) := eq_C_coeff_zero_of_natDegree_eq_zero hqdeg
        have htop := congrArg (fun r ↦ rightCoeff r (p ^ e)) hq
        rw [hqC, rightCoeff_mul_C, rightCoeff_C_mul_of_natDegree_le α (le_of_eq hdeg),
          rightCoeff_pPoly_top hp.one_lt e b] at htop
        have hc : coeff q 0 = α := by simpa using htop.symm
        rw [hqC, hc]
    have hcenter : ∀ j < e, b (j + 1) ∈ Subring.center B := fun j hj ↦
      Subring.mem_center_iff.mpr fun α ↦ by
        have heq := congrArg (fun r ↦ rightCoeff r (p ^ j)) (hCf α)
        rw [C_mul_pPoly_eq hp e b α, pPoly_mul_C_eq p e b α] at heq
        have hne : p ^ e ≠ p ^ j := fun h ↦ absurd (pow_injective_of_one_lt hp.one_lt h) (by omega)
        simp only [rightCoeff_add, rightCoeff_X_pow_mul_C, rightCoeff_finsetSum, rightCoeff_C,
          hne, Ne.symm (hpos j), ↓reduceIte, zero_add, add_zero] at heq
        have hkill : ∀ k ∈ Finset.range e, k ≠ j → p ^ k ≠ p ^ j := fun _ _ hkj h ↦
          hkj (pow_injective_of_one_lt hp.one_lt h)
        rw [Finset.sum_eq_single j (fun k hk hkj ↦ by simp only [hkill k hk hkj, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm),
          Finset.sum_eq_single j (fun k hk hkj ↦ by simp only [hkill k hk hkj, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)] at heq
        simpa only [↓reduceIte] using heq
    have hcomm : ∀ α : B, (D : B → B)^[p ^ e] α +
        ∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] α * b (j + 1) = b 0 * α - α * b 0 := fun α ↦ by
      have heq := congrArg (fun r ↦ rightCoeff r 0) (hCf α)
      rw [C_mul_pPoly_eq hp e b α, pPoly_mul_C_eq p e b α] at heq
      simp only [rightCoeff_add, rightCoeff_X_pow_mul_C, rightCoeff_finsetSum, rightCoeff_C,
        hpos, ↓reduceIte, zero_add, Finset.sum_const_zero] at heq
      exact eq_sub_of_add_eq heq
    have hfX_sub : f * X - X * f = 0 := by
      obtain ⟨q, hq⟩ := (hf.2 X).2
      have hdiff : (q - X) * f = f * X - X * f := by rw [sub_mul, hq]
      have hdeg_lt : (f * X - X * f).natDegree < p ^ e := by
        rw [pPoly_mul_X_sub_X_mul_pPoly]
        exact (natDegree_add_le _ _).trans_lt (max_lt
          (natDegree_finsetSum_lt_aux (pow_pos hp.pos e) fun j hj ↦
            (natDegree_X_pow_mul_C_le _ _).trans_lt
              (Nat.pow_lt_pow_right hp.one_lt (Finset.mem_range.mp hj)))
          (by rw [natDegree_C]; exact pow_pos hp.pos e))
      have hqX : q - X = 0 := by
        by_contra hne; have hmul := hf.monic.natDegree_mul hne; rw [hdiff, hdeg] at hmul; omega
      rw [← hdiff, hqX, zero_mul]
    rw [pPoly_mul_X_sub_X_mul_pPoly] at hfX_sub
    have hDb0 : D (b 0) = 0 := by
      have h0 := congrArg (fun r ↦ rightCoeff r 0) hfX_sub
      simp only [rightCoeff_add, rightCoeff_finsetSum, rightCoeff_X_pow_mul_C, rightCoeff_C,
        rightCoeff_zero, hpos, ↓reduceIte, Finset.sum_const_zero, zero_add] at h0
      exact h0
    have hDb : ∀ j < e, D (b (j + 1)) = 0 := fun j hj ↦ by
      have hj0 := congrArg (fun r ↦ rightCoeff r (p ^ j)) hfX_sub
      simp only [rightCoeff_add, rightCoeff_finsetSum, rightCoeff_X_pow_mul_C, rightCoeff_C,
        rightCoeff_zero, Ne.symm (hpos j), ↓reduceIte, add_zero] at hj0
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by
          simp only [show p ^ k ≠ p ^ j from fun h ↦ hkj (pow_injective_of_one_lt hp.one_lt h),
            ↓reduceIte])
        (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)] at hj0
      simpa only [↓reduceIte] using hj0
    exact ⟨hDb0, fun j hj ↦ ⟨hcenter j hj, hDb j hj⟩, hcomm⟩
  · rintro ⟨hDb0, hb, hcomm⟩
    obtain ⟨hCf, hfX⟩ := pPoly_comm_generators hp e b hDb0 hb hcomm
    exact isTwoSidedMonic_of_generators (monic_pPoly hp.one_lt e b)
      (fun α ↦ ⟨⟨C α, hCf α⟩, ⟨C α, (hCf α).symm⟩⟩) ⟨⟨X, hfX.symm⟩, ⟨X, hfX⟩⟩

/-- Every two-sided monic `p`-polynomial in characteristic `p` is central in `B[X; D]`. -/
theorem pPoly_mem_center_of_isTwoSidedMonic {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) :
    pPoly D p e b ∈ Subring.center (RightOreExtension (RingEquiv.refl B) D) := by
  obtain ⟨hDb0, hb, hcomm⟩ := (isTwoSidedMonic_pPoly_iff hp e b).mp hf
  obtain ⟨hCf, hfX⟩ := pPoly_comm_generators hp e b hDb0 hb hcomm
  rw [Subring.mem_center_iff]
  intro q; induction q using induction_on_mul with
  | C α => exact hCf α
  | X => exact hfX.symm
  | add _ _ hp1 hp2 => rw [add_mul, mul_add, hp1, hp2]
  | mul _ _ hp1 hp2 => rw [mul_assoc, hp2, ← mul_assoc, hp1, mul_assoc]

/-- Every right coefficient of a two-sided monic `p`-polynomial lies in `ker D`. -/
theorem der_rightCoeff_pPoly_eq_zero {D : RightSigmaDerivation (RingEquiv.refl B)}
    {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) (n : ℕ) :
    D (rightCoeff (pPoly D p e b) n) = 0 := by
  obtain ⟨hDb0, hb, _⟩ := (isTwoSidedMonic_pPoly_iff hp e b).mp hf
  by_cases hn0 : n = 0
  · subst hn0; rw [rightCoeff_pPoly_zero hp.one_lt e b, hDb0]
  · by_cases hnp : ∃ j ≤ e, n = p ^ j
    · rcases hnp with ⟨j, hje, rfl⟩
      rcases lt_or_eq_of_le hje with hlt | rfl
      · rw [rightCoeff_pPoly_prime_pow_lt hp.one_lt hlt b, (hb j hlt).2]
      · rw [rightCoeff_pPoly_top hp.one_lt j b, D.map_one]
    · rw [rightCoeff_pPoly_eq_zero b hn0 (fun j hje heq ↦ hnp ⟨j, hje, heq⟩), map_zero]

end IkehataCor17

/-! ### 3. Induced derivation `\tilde{D}`, fixed subring `V^{\tilde{D}}`, and trace `τ` -/

section TildeDerAndTrace

variable {B : Type*} [Ring B] [Algebra ℤ B]

/-- The inner derivation `h ↦ h * gen f - gen f * h` on `TwoSidedQuotient f`, extending `D` via
`tildeDer f (gen f ^ j * baseHom f c) = gen f ^ j * baseHom f (D c)`. -/
def tildeDer {D : RightSigmaDerivation (RingEquiv.refl B)}
    (f : RightOreExtension (RingEquiv.refl B) D) :
    TwoSidedQuotient f →+ TwoSidedQuotient f where
  toFun h := h * gen f - gen f * h
  map_zero' := by simp
  map_add' a b := by rw [add_mul, mul_add]; abel

section TildeDerAPI

variable {D : RightSigmaDerivation (RingEquiv.refl B)}
  (f : RightOreExtension (RingEquiv.refl B) D)

@[grind =] theorem tildeDer_apply (h : TwoSidedQuotient f) :
    tildeDer f h = h * gen f - gen f * h := rfl

/-- Leibniz rule for `tildeDer f`. -/
theorem tildeDer_mul (a b : TwoSidedQuotient f) :
    tildeDer f (a * b) = tildeDer f a * b + a * tildeDer f b := by
  simp only [tildeDer_apply, sub_mul, mul_sub, mul_assoc]; abel

@[simp, grind =] theorem tildeDer_one : tildeDer f 1 = 0 := by simp [tildeDer_apply]

@[simp, grind =] theorem tildeDer_gen : tildeDer f (gen f) = 0 := by simp [tildeDer_apply]

@[simp, grind =] theorem tildeDer_gen_pow (j : ℕ) : tildeDer f (gen f ^ j) = 0 := by
  rw [tildeDer_apply, ← pow_succ, pow_succ', sub_self]

/-- On the base ring `B`, `tildeDer f` agrees with `D`. -/
@[simp, grind =] theorem tildeDer_baseHom (a : B) :
    tildeDer f (baseHom f a) = baseHom f (D a) := by
  rw [tildeDer_apply, baseHom_mul_gen]; simp

/-- Right-basis action `tildeDer f (gen f ^ j * baseHom f c) = gen f ^ j * baseHom f (D c)`. -/
@[simp, grind =] theorem tildeDer_gen_pow_mul_baseHom (j : ℕ) (c : B) :
    tildeDer f (gen f ^ j * baseHom f c) = gen f ^ j * baseHom f (D c) := by
  rw [tildeDer_mul, tildeDer_gen_pow, zero_mul, zero_add, tildeDer_baseHom]

/-- Iterated action of `tildeDer f` on `gen f ^ j * baseHom f c`. -/
theorem iterate_tildeDer_gen_pow_mul_baseHom (k j : ℕ) (c : B) :
    (tildeDer f)^[k] (gen f ^ j * baseHom f c) = gen f ^ j * baseHom f ((D : B → B)^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tildeDer_gen_pow_mul_baseHom,
      Function.iterate_succ_apply']

/-- Iterated action of `tildeDer f` on `baseHom f c`. -/
theorem iterate_tildeDer_baseHom (k : ℕ) (c : B) :
    (tildeDer f)^[k] (baseHom f c) = baseHom f ((D : B → B)^[k] c) := by
  simpa using iterate_tildeDer_gen_pow_mul_baseHom f k 0 c

/-- Commutation relation `h * gen f = gen f * h + tildeDer f h`. -/
theorem mul_gen_eq_gen_mul_add_tildeDer (h : TwoSidedQuotient f) :
    h * gen f = gen f * h + tildeDer f h := by rw [tildeDer_apply]; abel

/-- Higher commutation formula
`h * gen f ^ k = ∑ i ∈ range (k + 1), k.choose i • (gen f ^ i * (tildeDer f)^[k - i] h)`. -/
theorem mul_gen_pow_eq_sum_iterate_tildeDer (k : ℕ) (h : TwoSidedQuotient f) :
    h * gen f ^ k =
      ∑ i ∈ Finset.range (k + 1), k.choose i • (gen f ^ i * (tildeDer f)^[k - i] h) := by
  induction k with
  | zero => simp
  | succ m ih =>
    let T : ℕ → ℕ → TwoSidedQuotient f := fun n j ↦ gen f ^ j * (tildeDer f)^[n - j] h
    have hmul : h * gen f ^ (m + 1) =
        (∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) (j + 1)) +
          ∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) j := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp only [T]
      rw [smul_mul_assoc, mul_assoc, mul_gen_eq_gen_mul_add_tildeDer, mul_add, ← mul_assoc,
        ← pow_succ, Nat.succ_sub_succ_eq_sub,
        Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        Function.iterate_succ_apply', nsmul_add]
    have h2 : ∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) j =
        (∑ j ∈ Finset.range (m + 1), m.choose (j + 1) • T (m + 1) (j + 1)) + T (m + 1) 0 := by
      rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, one_nsmul,
        Finset.sum_range_succ (fun j ↦ m.choose (j + 1) • T (m + 1) (j + 1)) m,
        Nat.choose_succ_self, zero_nsmul, add_zero]
    rw [hmul, h2, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1),
      Nat.choose_zero_right, one_nsmul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← add_nsmul, Nat.choose_succ_succ]

/-- Iterates of `tildeDer f` are additive. -/
theorem iterate_tildeDer_add (k : ℕ) (a b : TwoSidedQuotient f) :
    (tildeDer f)^[k] (a + b) = (tildeDer f)^[k] a + (tildeDer f)^[k] b := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

theorem iterate_tildeDer_zero (k : ℕ) : (tildeDer f)^[k] 0 = 0 :=
  Function.iterate_fixed (map_zero (tildeDer f)) k

/-- Iterates of `tildeDer f` commute with finite sums. -/
theorem iterate_tildeDer_finsetSum {ι : Type*} (s : Finset ι)
    (g : ι → TwoSidedQuotient f) (k : ℕ) :
    (tildeDer f)^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, (tildeDer f)^[k] (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_tildeDer_add, ih]

/-- Left multiplication by an element of `ker (tildeDer f)` commutes with `(tildeDer f)^[k]`. -/
theorem iterate_tildeDer_mul_left_of_eq_zero (k : ℕ) {v : TwoSidedQuotient f}
    (hv : tildeDer f v = 0) (h : TwoSidedQuotient f) :
    (tildeDer f)^[k] (v * h) = v * (tildeDer f)^[k] h := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tildeDer_mul, hv,
      zero_mul, zero_add]

/-- Right multiplication by an element of `ker (tildeDer f)` commutes with `(tildeDer f)^[k]`. -/
theorem iterate_tildeDer_mul_right_of_eq_zero (k : ℕ) {v : TwoSidedQuotient f}
    (hv : tildeDer f v = 0) (h : TwoSidedQuotient f) :
    (tildeDer f)^[k] (h * v) = (tildeDer f)^[k] h * v := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tildeDer_mul, hv,
      mul_zero, add_zero]

/-- `tildeDer f` preserves the centralizer subring `V_A(B)`. -/
theorem tildeDer_mem_centralizerSubring {h : TwoSidedQuotient f}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f)) :
    tildeDer f h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) := by
  rw [PaperLib.RingExtension.mem_centralizerSubring_iff] at hh ⊢
  intro α
  have hαx : baseHom f α * gen f = gen f * baseHom f α + baseHom f (D α) := by
    simpa using baseHom_mul_gen f α
  have h1 : baseHom f α * (h * gen f - gen f * h) =
      (h * gen f - gen f * h) * baseHom f α + (h * baseHom f (D α) - baseHom f (D α) * h) := by
    calc baseHom f α * (h * gen f - gen f * h)
        = (h * baseHom f α) * gen f - (gen f * baseHom f α + baseHom f (D α)) * h := by
            rw [mul_sub, ← mul_assoc, ← hh α, ← mul_assoc, hαx]
      _ = h * (gen f * baseHom f α + baseHom f (D α)) -
            gen f * (h * baseHom f α) - baseHom f (D α) * h := by
            rw [add_mul, mul_assoc, mul_assoc, hαx, ← hh α]; abel
      _ = (h * gen f - gen f * h) * baseHom f α +
            (h * baseHom f (D α) - baseHom f (D α) * h) := by
            rw [mul_add, sub_mul, mul_assoc, mul_assoc]; abel
  rw [hh (D α), sub_self, add_zero] at h1; exact h1.symm

/-- All iterates of `tildeDer f` preserve the centralizer subring `V_A(B)`. -/
theorem iterate_tildeDer_mem_centralizerSubring (k : ℕ) {h : TwoSidedQuotient f}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f)) :
    (tildeDer f)^[k] h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) := by
  induction k with
  | zero => exact hh
  | succ _ ih => rw [Function.iterate_succ_apply']; exact tildeDer_mem_centralizerSubring f ih

/-- The fixed subring `V^{\tilde{D}} = {v ∈ V_A(B) | \tilde{D}(v) = 0}`. -/
def derFixedCentralizerSubring : Subring (TwoSidedQuotient f) where
  carrier := {v : TwoSidedQuotient f |
    v ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) ∧ tildeDer f v = 0}
  mul_mem' {a b} ha hb :=
    ⟨(PaperLib.RingExtension.centralizerSubring (baseHom f)).mul_mem ha.1 hb.1, by
      rw [tildeDer_mul, ha.2, hb.2, zero_mul, mul_zero, add_zero]⟩
  one_mem' := ⟨(PaperLib.RingExtension.centralizerSubring (baseHom f)).one_mem, tildeDer_one f⟩
  add_mem' {a b} ha hb :=
    ⟨(PaperLib.RingExtension.centralizerSubring (baseHom f)).add_mem ha.1 hb.1, by
      rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(PaperLib.RingExtension.centralizerSubring (baseHom f)).zero_mem, map_zero _⟩
  neg_mem' {a} ha :=
    ⟨(PaperLib.RingExtension.centralizerSubring (baseHom f)).neg_mem ha.1,
      by rw [map_neg, ha.2, neg_zero]⟩

@[simp, grind =] theorem mem_derFixedCentralizerSubring_iff {v : TwoSidedQuotient f} :
    v ∈ derFixedCentralizerSubring f ↔
      v ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) ∧ tildeDer f v = 0 := Iff.rfl

theorem derFixedCentralizerSubring_le_centralizerSubring :
    derFixedCentralizerSubring f ≤ PaperLib.RingExtension.centralizerSubring (baseHom f) :=
  fun _ hv ↦ hv.1

/-- `V^{\tilde{D}}` coincides with the center `Subring.center (TwoSidedQuotient f)`. -/
theorem derFixedCentralizerSubring_eq_center :
    derFixedCentralizerSubring f = Subring.center (TwoSidedQuotient f) := by
  ext v
  rw [mem_derFixedCentralizerSubring_iff, PaperLib.RingExtension.mem_centralizerSubring_iff,
    tildeDer_apply, sub_eq_zero, Subring.mem_center_iff]
  refine ⟨fun ⟨hB, hX⟩ z ↦ ?_, fun hv ↦ ⟨fun α ↦ (hv (baseHom f α)).symm, (hv (gen f)).symm⟩⟩
  obtain ⟨p, rfl⟩ := quotMk_surjective f z
  induction p using induction_on_mul with
  | C α => rw [quotMk_C]; exact (hB α).symm
  | X => rw [quotMk_X]; exact hX.symm
  | add _ _ hp1 hp2 => rw [map_add, add_mul, mul_add, hp1, hp2]
  | mul _ _ hp1 hp2 => rw [map_mul, mul_assoc, hp2, ← mul_assoc, hp1, mul_assoc]

end TildeDerAPI

/-- The differential trace map
`τ(h) = \tilde{D}^{p ^ e - 1}(h) + ∑_{j < e} \tilde{D}^{p ^ j - 1}(h) b_{j + 1}`. -/
def derTrace (D : RightSigmaDerivation (RingEquiv.refl B)) (p e : ℕ) (b : ℕ → B) :
    TwoSidedQuotient (pPoly D p e b) →+ TwoSidedQuotient (pPoly D p e b) where
  toFun h :=
    (tildeDer (pPoly D p e b))^[p ^ e - 1] h +
      ∑ j ∈ Finset.range e,
        (tildeDer (pPoly D p e b))^[p ^ j - 1] h * baseHom (pPoly D p e b) (b (j + 1))
  map_zero' := by simp
  map_add' _ _ := by simp only [iterate_tildeDer_add, add_mul, Finset.sum_add_distrib]; abel

@[simp, grind =] theorem derTrace_apply (D : RightSigmaDerivation (RingEquiv.refl B))
    (p e : ℕ) (b : ℕ → B) (h : TwoSidedQuotient (pPoly D p e b)) :
    derTrace D p e b h =
      (tildeDer (pPoly D p e b))^[p ^ e - 1] h +
        ∑ j ∈ Finset.range e,
          (tildeDer (pPoly D p e b))^[p ^ j - 1] h * baseHom (pPoly D p e b) (b (j + 1)) := rfl

section DerTraceAPI

variable {D : RightSigmaDerivation (RingEquiv.refl B)} {p : ℕ}

/-- Left `V^{\tilde{D}}`-linearity of `derTrace`. -/
theorem derTrace_mul_left (e : ℕ) (b : ℕ → B) {v : TwoSidedQuotient (pPoly D p e b)}
    (hv : v ∈ derFixedCentralizerSubring (pPoly D p e b))
    (h : TwoSidedQuotient (pPoly D p e b)) :
    derTrace D p e b (v * h) = v * derTrace D p e b h := by
  simp only [derTrace_apply, iterate_tildeDer_mul_left_of_eq_zero _ _ hv.2, mul_add,
    Finset.mul_sum, mul_assoc]

/-- Right `V^{\tilde{D}}`-linearity of `derTrace`. -/
theorem derTrace_mul_right (e : ℕ) (b : ℕ → B) (h : TwoSidedQuotient (pPoly D p e b))
    {v : TwoSidedQuotient (pPoly D p e b)}
    (hv : v ∈ derFixedCentralizerSubring (pPoly D p e b)) :
    derTrace D p e b (h * v) = derTrace D p e b h * v := by
  simp only [derTrace_apply, iterate_tildeDer_mul_right_of_eq_zero _ _ hv.2, add_mul,
    Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_assoc, mul_assoc,
      (PaperLib.RingExtension.mem_centralizerSubring_iff
        (baseHom (pPoly D p e b))).mp hv.1 (b (j + 1))]

/-- On `ker (tildeDer (pPoly D p e b))`, `derTrace` reduces to right multiplication by
`rightCoeff (pPoly D p e b) 1`. -/
theorem derTrace_of_tildeDer_eq_zero (hp : 1 < p) (e : ℕ) (b : ℕ → B)
    {h : TwoSidedQuotient (pPoly D p e b)} (hh : tildeDer (pPoly D p e b) h = 0) :
    derTrace D p e b h = h * baseHom (pPoly D p e b) (rightCoeff (pPoly D p e b) 1) := by
  have hiter : ∀ n : ℕ, 0 < n → (tildeDer (pPoly D p e b))^[n] h = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Function.iterate_succ_apply, hh, iterate_tildeDer_zero]
  cases e with
  | zero =>
    rw [derTrace_apply, pow_zero, Nat.sub_self, Function.iterate_zero_apply, Finset.range_zero,
      Finset.sum_empty, add_zero, show rightCoeff (pPoly D p 0 b) 1 = 1 by
        simpa using rightCoeff_pPoly_top (D := D) hp 0 b, map_one, mul_one]
  | succ e' =>
    have hpe : 0 < p ^ (e' + 1) - 1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ hp (Nat.succ_ne_zero e'))
    rw [derTrace_apply, hiter _ hpe, zero_add, Finset.sum_range_succ', pow_zero, Nat.sub_self,
      Function.iterate_zero_apply, rightCoeff_pPoly_one_of_pos hp (Nat.succ_pos e') b,
      Finset.sum_eq_zero (fun j _ ↦ by
        rw [hiter _ (Nat.sub_pos_of_lt (one_lt_pow₀ hp (Nat.succ_ne_zero j))), zero_mul]),
      zero_add]

/-- For `0 < e` and `h ∈ ker (tildeDer f)`, `derTrace D p e b h = h * baseHom f (b 1)`. -/
theorem derTrace_of_tildeDer_eq_zero_of_pos (hp : 1 < p) {e : ℕ} (he : 0 < e) (b : ℕ → B)
    {h : TwoSidedQuotient (pPoly D p e b)} (hh : tildeDer (pPoly D p e b) h = 0) :
    derTrace D p e b h = h * baseHom (pPoly D p e b) (b 1) := by
  rw [derTrace_of_tildeDer_eq_zero hp e b hh, rightCoeff_pPoly_one_of_pos hp he b]

variable [CharP B p]

/-- On `TwoSidedQuotient (pPoly D p e b)`, `derTrace` preserves `V_A(B)`. -/
theorem derTrace_mem_centralizerSubring (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    derTrace D p e b h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b)) := by
  obtain ⟨_, hb, _⟩ := (isTwoSidedMonic_pPoly_iff hp e b).mp hf
  refine (PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))).add_mem
    (iterate_tildeDer_mem_centralizerSubring _ _ hh)
    (sum_mem fun j hj ↦
      (PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))).mul_mem
      (iterate_tildeDer_mem_centralizerSubring _ _ hh)
      ((PaperLib.RingExtension.mem_centralizerSubring_iff _).mpr fun α ↦ by
        rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp (hb j (Finset.mem_range.mp hj)).1 α]))

/-- `\tilde{D}` commutes with `derTrace` on all of `TwoSidedQuotient (pPoly D p e b)`. -/
theorem tildeDer_derTrace_eq_derTrace_tildeDer (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) (h : TwoSidedQuotient (pPoly D p e b)) :
    tildeDer (pPoly D p e b) (derTrace D p e b h) =
      derTrace D p e b (tildeDer (pPoly D p e b) h) := by
  obtain ⟨_, hb, _⟩ := (isTwoSidedMonic_pPoly_iff hp e b).mp hf
  rw [derTrace_apply, derTrace_apply, map_add, map_sum, ← Function.iterate_succ_apply' (tildeDer _),
    ← Function.iterate_succ_apply (tildeDer _)]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [tildeDer_mul, tildeDer_baseHom, (hb j (Finset.mem_range.mp hj)).2, map_zero, mul_zero,
      add_zero, ← Function.iterate_succ_apply' (tildeDer _),
      ← Function.iterate_succ_apply (tildeDer _)]

/-- For every `h ∈ V_A(B)`, `\tilde{D}(τ(h)) = 0`. -/
theorem tildeDer_derTrace_eq_zero (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    tildeDer (pPoly D p e b) (derTrace D p e b h) = 0 := by
  let f := pPoly D p e b
  obtain ⟨hDb0, hb, hcomm⟩ := (isTwoSidedMonic_pPoly_iff hp e b).mp hf
  have hstep : tildeDer f (derTrace D p e b h) =
      (tildeDer f)^[p ^ e] h +
        ∑ j ∈ Finset.range e, (tildeDer f)^[p ^ j] h * baseHom f (b (j + 1)) := by
    rw [derTrace_apply, map_add, map_sum, ← Function.iterate_succ_apply' (tildeDer f),
      Nat.succ_eq_add_one, Nat.sub_add_cancel (pow_pos hp.pos e)]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [tildeDer_mul, tildeDer_baseHom, (hb j (Finset.mem_range.mp hj)).2, map_zero, mul_zero,
        add_zero, ← Function.iterate_succ_apply' (tildeDer f), Nat.succ_eq_add_one,
        Nat.sub_add_cancel (pow_pos hp.pos j)]
  change tildeDer f (derTrace D p e b h) = 0; rw [hstep]
  let c := (rightBasisEquiv hf).symm h
  have hh_eq : h = ∑ i : Fin f.natDegree, gen f ^ (i : ℕ) * baseHom f (c i) :=
    ((rightBasisEquiv hf).apply_symm_apply h).symm
  have hb0_comm : ∀ n : ℕ, gen f ^ n * baseHom f (b 0) = baseHom f (b 0) * gen f ^ n := by
    have hb0x : baseHom f (b 0) * gen f = gen f * baseHom f (b 0) := by
      simpa [hDb0] using baseHom_mul_gen f (b 0)
    intro n; induction n with
    | zero => simp
    | succ _ ih => rw [pow_succ, mul_assoc, ← hb0x, ← mul_assoc, ih, mul_assoc]
  conv_lhs => rw [hh_eq]
  simp_rw [iterate_tildeDer_finsetSum, iterate_tildeDer_gen_pow_mul_baseHom, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin f.natDegree,
      gen f ^ (i : ℕ) * baseHom f ((D : B → B)^[p ^ e] (c i)) +
        ∑ j ∈ Finset.range e,
          gen f ^ (i : ℕ) * baseHom f ((D : B → B)^[p ^ j] (c i)) * baseHom f (b (j + 1)) =
      baseHom f (b 0) * (gen f ^ (i : ℕ) * baseHom f (c i)) -
        (gen f ^ (i : ℕ) * baseHom f (c i)) * baseHom f (b 0) := fun i ↦ by
    calc _ = gen f ^ (i : ℕ) * baseHom f ((D : B → B)^[p ^ e] (c i) +
            ∑ j ∈ Finset.range e, (D : B → B)^[p ^ j] (c i) * b (j + 1)) := by
            rw [map_add, map_sum, mul_add, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]
      _ = gen f ^ (i : ℕ) * baseHom f (b 0 * c i - c i * b 0) := by rw [hcomm (c i)]
      _ = _ := by
            rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, hb0_comm (i : ℕ), mul_assoc,
              mul_assoc]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hh_eq]
  rw [(PaperLib.RingExtension.mem_centralizerSubring_iff (baseHom f)).mp hh (b 0), sub_self]

/-- The differential trace `derTrace` maps `V_A(B)` into `V^{\tilde{D}}`. -/
theorem derTrace_mem_derFixedCentralizerSubring (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    derTrace D p e b h ∈ derFixedCentralizerSubring (pPoly D p e b) :=
  ⟨derTrace_mem_centralizerSubring hp e b hf hh, tildeDer_derTrace_eq_zero hp e b hf hh⟩

/-- For every `h ∈ V_A(B)`, `τ(\tilde{D}(h)) = 0`. -/
theorem derTrace_tildeDer_eq_zero (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (hf : IsTwoSidedMonic (pPoly D p e b)) {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    derTrace D p e b (tildeDer (pPoly D p e b) h) = 0 := by
  rw [← tildeDer_derTrace_eq_derTrace_tildeDer hp e b hf h]
  exact tildeDer_derTrace_eq_zero hp e b hf hh

end DerTraceAPI
end TildeDerAndTrace

/-! ### 4. Higher derivation power rule and universal lifting on `p`-polynomials -/

section DerivationPowerRule

variable {B : Type*} [Ring B] [Algebra ℤ B] {D : RightSigmaDerivation (RingEquiv.refl B)}

/-- Binomial power rule for any sequence `d : ℕ → TwoSidedQuotient f` satisfying
`d 0 = 0` and `d (k + 1) = d k * gen f + gen f ^ k * g`. -/
theorem der_gen_pow_eq_sum (f : RightOreExtension (RingEquiv.refl B) D)
    (d : ℕ → TwoSidedQuotient f) (g : TwoSidedQuotient f)
    (h0 : d 0 = 0) (hsucc : ∀ k, d (k + 1) = d k * gen f + gen f ^ k * g) (k : ℕ) :
    d k = ∑ j ∈ Finset.range k, k.choose j • (gen f ^ j * (tildeDer f)^[k - 1 - j] g) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    cases k with
    | zero => simp [hsucc, h0]
    | succ m =>
      let T : ℕ → TwoSidedQuotient f := fun j ↦ gen f ^ j * (tildeDer f)^[m + 1 - j] g
      have hmul : d (m + 1) * gen f =
          (∑ j ∈ Finset.range (m + 1), (m + 1).choose j • T (j + 1)) +
            ∑ j ∈ Finset.range (m + 1), (m + 1).choose j • T j := by
        rw [ih, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < m + 1 := Finset.mem_range.mp hj; dsimp only [T]
        rw [smul_mul_assoc, mul_assoc, mul_gen_eq_gen_mul_add_tildeDer, mul_add, ← mul_assoc,
          ← pow_succ, nsmul_add, show m + 1 - 1 - j = m + 1 - (j + 1) by omega,
          ← Function.iterate_succ_apply' (tildeDer f), Nat.succ_eq_add_one,
          show m + 1 - (j + 1) + 1 = m + 1 - j by omega]
      have h1 : (∑ j ∈ Finset.range (m + 1), (m + 1).choose j • T (j + 1)) +
            gen f ^ (m + 1) * g =
          (∑ j ∈ Finset.range m, (m + 1).choose j • T (j + 1)) +
            (m + 2).choose (m + 1) • T (m + 1) := by
        rw [Finset.sum_range_succ, add_assoc]; congr 1
        have hT : T (m + 1) = gen f ^ (m + 1) * g := by simp [T]
        rw [hT, Nat.choose_succ_self_right, Nat.choose_succ_self_right,
          (succ_nsmul (gen f ^ (m + 1) * g) (m + 1)).symm]
      have h2 : ∑ j ∈ Finset.range (m + 1), (m + 1).choose j • T j =
          T 0 + ∑ j ∈ Finset.range m, (m + 1).choose (j + 1) • T (j + 1) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, one_nsmul, add_comm]
      have hmid : (∑ j ∈ Finset.range m, (m + 1).choose j • T (j + 1)) +
            (∑ j ∈ Finset.range m, (m + 1).choose (j + 1) • T (j + 1)) =
          ∑ j ∈ Finset.range m, (m + 2).choose (j + 1) • T (j + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← add_nsmul, show (m + 2).choose (j + 1) = (m + 1).choose j + (m + 1).choose (j + 1)
            from Nat.choose_succ_succ (m + 1) j]
      have htot : ∑ j ∈ Finset.range (m + 2), (m + 2).choose j • T j =
            T 0 + (∑ j ∈ Finset.range m, (m + 2).choose (j + 1) • T (j + 1)) +
              (m + 2).choose (m + 1) • T (m + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right, one_nsmul]; abel
      have hT_eq : ∀ j ∈ Finset.range (m + 2),
          (m + 2).choose j • (gen f ^ j * (tildeDer f)^[m + 2 - 1 - j] g) =
            (m + 2).choose j • T j := fun _ _ ↦ rfl
      rw [hsucc (m + 1), hmul, add_right_comm, h1, h2, Finset.sum_congr rfl hT_eq, htot, ← hmid]
      abel

/-- Evaluation of `liftDer (quotMk f) g hg` on `X ^ k`. -/
theorem liftDer_X_pow_eq_sum (f : RightOreExtension (RingEquiv.refl B) D)
    (g : TwoSidedQuotient f)
    (hg : ∀ α : B, quotMk f (C α) * g = g * quotMk f (C ((RingEquiv.refl B) α))) (k : ℕ) :
    liftDer (quotMk f) g hg (X ^ k) =
      ∑ j ∈ Finset.range k, k.choose j • (gen f ^ j * (tildeDer f)^[k - 1 - j] g) :=
  der_gen_pow_eq_sum f (fun k ↦ liftDer (quotMk f) g hg (X ^ k)) g
    (by rw [pow_zero, ← C_one, liftDer_C])
    (fun k ↦ by rw [pow_succ, liftDer_mul, liftDer_X, map_pow (quotMk f), quotMk_X]) k

/-- Evaluation of `liftDer (quotMk f) g hg` on `pPoly D p e b` equals `derTrace D p e b g`. -/
theorem liftDer_pPoly_eq_derTrace {p : ℕ} [CharP B p] (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B)
    (g : TwoSidedQuotient (pPoly D p e b))
    (hg : ∀ α : B, quotMk (pPoly D p e b) (C α) * g =
      g * quotMk (pPoly D p e b) (C ((RingEquiv.refl B) α))) :
    liftDer (quotMk (pPoly D p e b)) g hg (pPoly D p e b) = derTrace D p e b g := by
  let f := pPoly D p e b
  have hpow : ∀ k : ℕ, liftDer (quotMk f) g hg (X ^ (p ^ k)) =
      (tildeDer f)^[p ^ k - 1] g := fun k ↦ by
    rw [liftDer_X_pow_eq_sum f g hg (p ^ k),
      Finset.sum_eq_single 0
        (fun j hj hj0 ↦ nsmul_eq_zero_of_charP_of_dvd (baseHom f)
          (hp.dvd_choose_pow hj0 (Nat.ne_of_lt (Finset.mem_range.mp hj))) _)
        (fun hmem ↦ absurd (Finset.mem_range.mpr (pow_pos hp.pos k)) hmem)]
    simp
  change liftDer (quotMk f) g hg (X ^ (p ^ e) +
      (∑ j ∈ Finset.range e, X ^ (p ^ j) * C (b (j + 1))) + C (b 0)) = derTrace D p e b g
  rw [map_add, map_add, liftDer_C, add_zero, map_sum, hpow e, derTrace_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [liftDer_mul, liftDer_C, mul_zero, add_zero, quotMk_C, hpow j]

end DerivationPowerRule

/-! ### 5. Hockey-stick / Lucas Horner identity and derivation-type separability -/

section HornerTraceAndSeparability

variable {B : Type*} [Ring B] [Algebra ℤ B] {D : RightSigmaDerivation (RingEquiv.refl B)}

private theorem subsingleton_twoSidedQuotient [Subsingleton B]
    (f : RightOreExtension (RingEquiv.refl B) D) : Subsingleton (TwoSidedQuotient f) :=
  subsingleton_of_zero_eq_one <| by
    rw [← map_zero (baseHom f), ← map_one (baseHom f), Subsingleton.elim (0 : B) 1]

private theorem sum_range_triangle_reindex {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range (k + 1), F k i =
      ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r), F (i + r) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
    dsimp only at h1 h2; exact Sigma.ext (by omega) (heq_of_eq h2)
  · intro y hy; simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨y.2 + y.1, y.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext (Nat.add_sub_cancel_left y.2 y.1) (heq_of_eq rfl)⟩
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only; rw [show x.2 + (x.1 - x.2) = x.1 by omega]

private theorem sum_range_Icc_swap {M : Type*} [AddCommMonoid M] (m r : ℕ)
    (G : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (m - r), ∑ s ∈ Finset.Icc (i + r + 1) m, G i s =
      ∑ s ∈ Finset.Icc (r + 1) m, ∑ i ∈ Finset.range (s - r), G i s := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
  · intro _ _ _ _ heq
    exact Sigma.ext (congrArg Sigma.snd heq) (heq_of_eq (congrArg Sigma.fst heq))
  · intro y hy; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
    refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega

/-- **Hockey-stick / Lucas Horner identity**: for any two-sided monic `p`-polynomial
`f = pPoly D p e b` in characteristic `p` and any `h ∈ V_A(B)`,
`∑ k ∈ range (p ^ e), hornerElem f k * h * gen f ^ k = derTrace D p e b h`. -/
theorem sum_hornerElem_mul_gen_pow_eq_derTrace {p : ℕ} [CharP B p] (hp : Nat.Prime p)
    (e : ℕ) (b : ℕ → B) (hf : IsTwoSidedMonic (pPoly D p e b))
    {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    ∑ k ∈ Finset.range (p ^ e),
        hornerElem (pPoly D p e b) k * h * gen (pPoly D p e b) ^ k =
      derTrace D p e b h := by
  let f := pPoly D p e b
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have := subsingleton_twoSidedQuotient f; exact Subsingleton.elim _ _
  have hdeg : f.natDegree = p ^ e := natDegree_pPoly hp.one_lt e b
  have hrc_comm : ∀ s i : ℕ,
      baseHom f (rightCoeff f s) * gen f ^ i = gen f ^ i * baseHom f (rightCoeff f s) := by
    intro s i
    have h1 : baseHom f (rightCoeff f s) * gen f = gen f * baseHom f (rightCoeff f s) := by
      rw [baseHom_mul_gen, der_rightCoeff_pPoly_eq_zero hp e b hf s, map_zero, add_zero]; rfl
    induction i with
    | zero => simp
    | succ _ ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc]
  have hhorner_mul : ∀ i r : ℕ,
      hornerElem f (i + r) * gen f ^ i =
        ∑ s ∈ Finset.Icc (i + r + 1) (p ^ e),
          gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) := fun i r ↦ by
    rw [hornerElem_def, hdeg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : i + r + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [mul_assoc, hrc_comm s i, ← mul_assoc, ← pow_add,
      show s - (i + r) - 1 + i = s - r - 1 by omega]
  change ∑ k ∈ Finset.range (p ^ e), hornerElem f k * h * gen f ^ k = derTrace D p e b h
  calc ∑ k ∈ Finset.range (p ^ e), hornerElem f k * h * gen f ^ k
      = ∑ k ∈ Finset.range (p ^ e), ∑ i ∈ Finset.range (k + 1),
          k.choose i • (hornerElem f k * gen f ^ i * (tildeDer f)^[k - i] h) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_assoc, mul_gen_pow_eq_sum_iterate_tildeDer f k h, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, mul_assoc]
    _ = ∑ r ∈ Finset.range (p ^ e), ∑ i ∈ Finset.range (p ^ e - r),
          (i + r).choose r • (hornerElem f (i + r) * gen f ^ i * (tildeDer f)^[r] h) := by
          rw [sum_range_triangle_reindex (p ^ e)]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Nat.add_sub_cancel_left, Nat.choose_symm_add]
    _ = ∑ r ∈ Finset.range (p ^ e), ∑ s ∈ Finset.Icc (r + 1) (p ^ e),
          s.choose (r + 1) •
            (gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) * (tildeDer f)^[r] h) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h1 : ∑ i ∈ Finset.range (p ^ e - r),
              (i + r).choose r • (hornerElem f (i + r) * gen f ^ i * (tildeDer f)^[r] h) =
              ∑ i ∈ Finset.range (p ^ e - r), ∑ s ∈ Finset.Icc (i + r + 1) (p ^ e),
                (i + r).choose r •
                  (gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) * (tildeDer f)^[r] h) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hhorner_mul i r, Finset.sum_mul, Finset.smul_sum]
          rw [h1, sum_range_Icc_swap (p ^ e) r]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsr : r + 1 ≤ s := (Finset.mem_Icc.mp hs).1
          rw [← Finset.sum_smul, show s - r = (s - r - 1) + 1 by omega,
            Nat.sum_range_add_choose (s - r - 1) r, show s - r - 1 + r + 1 = s by omega]
    _ = ∑ s ∈ Finset.Icc 1 (p ^ e), ∑ r ∈ Finset.range s,
          s.choose (r + 1) •
            (gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) * (tildeDer f)^[r] h) := by
          simpa only [Nat.sub_zero, add_zero, zero_add] using
            sum_range_Icc_swap (p ^ e) 0 (fun r s ↦ s.choose (r + 1) •
              (gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) * (tildeDer f)^[r] h))
    _ = ∑ s ∈ (Finset.range (e + 1)).image (fun j ↦ p ^ j), ∑ r ∈ Finset.range s,
          s.choose (r + 1) •
            (gen f ^ (s - r - 1) * baseHom f (rightCoeff f s) * (tildeDer f)^[r] h) := by
          symm; refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
          · rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
            exact Finset.mem_Icc.mpr ⟨pow_pos hp.pos j,
              Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
          · have hs1 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
            have hnp : ∀ j ≤ e, s ≠ p ^ j := fun j hje heq ↦
              hnot (Finset.mem_image.mpr
                ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hje), heq.symm⟩)
            exact Finset.sum_eq_zero fun _ _ ↦ by
              rw [rightCoeff_pPoly_eq_zero b hs1 hnp, map_zero, mul_zero, zero_mul, smul_zero]
    _ = ∑ j ∈ Finset.range (e + 1),
          (tildeDer f)^[p ^ j - 1] h * baseHom f (rightCoeff f (p ^ j)) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ pow_injective_of_one_lt hp.one_lt h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpos : 0 < p ^ j := pow_pos hp.pos j
          rw [Finset.sum_eq_single (p ^ j - 1)
            (fun r hr hrne ↦ by
              have hlt : r < p ^ j := Finset.mem_range.mp hr
              exact nsmul_eq_zero_of_charP_of_dvd (baseHom f)
                (hp.dvd_choose_pow (Nat.succ_ne_zero r) (by omega)) _)
            (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem),
            Nat.sub_add_cancel hpos, Nat.choose_self, one_nsmul,
            show p ^ j - (p ^ j - 1) - 1 = 0 by omega, pow_zero, one_mul]
          exact ((PaperLib.RingExtension.mem_centralizerSubring_iff (baseHom f)).mp
            (iterate_tildeDer_mem_centralizerSubring f (p ^ j - 1) hh) (rightCoeff f (p ^ j))).symm
    _ = derTrace D p e b h := by
          rw [Finset.sum_range_succ, rightCoeff_pPoly_top hp.one_lt e b, map_one, mul_one,
            add_comm, derTrace_apply]
          congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [rightCoeff_pPoly_prime_pow_lt hp.one_lt (Finset.mem_range.mp hj) b]

/-- Degree-indexed form of `sum_hornerElem_mul_gen_pow_eq_derTrace`. -/
theorem sum_range_natDegree_hornerElem_mul_gen_pow_eq_derTrace {p : ℕ} [CharP B p]
    (hp : Nat.Prime p) (e : ℕ) (b : ℕ → B) (hf : IsTwoSidedMonic (pPoly D p e b))
    {h : TwoSidedQuotient (pPoly D p e b)}
    (hh : h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b))) :
    ∑ k ∈ Finset.range (pPoly D p e b).natDegree,
        hornerElem (pPoly D p e b) k * h * gen (pPoly D p e b) ^ k =
      derTrace D p e b h := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have := subsingleton_twoSidedQuotient (pPoly D p e b); exact Subsingleton.elim _ _
  · rw [natDegree_pPoly hp.one_lt e b]
    exact sum_hornerElem_mul_gen_pow_eq_derTrace hp e b hf hh

/-- A two-sided monic `p`-polynomial `pPoly D p e b` in prime characteristic `p` is separable if
and only if `∃ h ∈ V_A(B), derTrace D p e b h = 1`. -/
theorem isSeparable_pPoly_iff_exists_derTrace_eq_one {p : ℕ} [CharP B p] (hp : Nat.Prime p)
    (e : ℕ) (b : ℕ → B) (hf : IsTwoSidedMonic (pPoly D p e b)) :
    PaperLib.RingExtension.IsSeparable (baseHom (pPoly D p e b)) ↔
      ∃ h ∈ PaperLib.RingExtension.centralizerSubring (baseHom (pPoly D p e b)),
        derTrace D p e b h = 1 := by
  let f := pPoly D p e b
  have hid : ∀ (k : ℕ) (α : B), ((RingEquiv.refl B : B → B)^[k]) α = α := fun k α ↦ by
    induction k with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [isSeparable_twoSidedQuotient_iff hf]
  refine exists_congr fun h ↦ ?_
  have hmem : (∀ α : B,
      baseHom f (((RingEquiv.refl B : B → B)^[f.natDegree - 1]) α) * h = h * baseHom f α) ↔
      h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) := by
    rw [PaperLib.RingExtension.mem_centralizerSubring_iff]
    exact forall_congr' fun α ↦ by rw [hid (f.natDegree - 1) α, eq_comm]
  exact ⟨fun ⟨hh, hsum⟩ ↦ ⟨hmem.mp hh, by
      rwa [sum_range_natDegree_hornerElem_mul_gen_pow_eq_derTrace hp e b hf (hmem.mp hh)] at hsum⟩,
    fun ⟨hh, htr⟩ ↦ ⟨hmem.mpr hh, by
      rwa [sum_range_natDegree_hornerElem_mul_gen_pow_eq_derTrace hp e b hf hh]⟩⟩

end HornerTraceAndSeparability

/-! ### 6. Concrete nontrivial witness -/

section Witness

/-- Over `ZMod 2` with zero derivation, `X ^ 2 + X` is a two-sided monic `2`-polynomial of degree
`2` with nontrivial quotient ring, `derTrace 0 2 1 b 1 = 1`, and separable extension. -/
theorem isTwoSidedMonic_and_isSeparable_X_sq_add_X_zmodTwo :
    let b : ℕ → ZMod 2 := fun k ↦ if k = 1 then 1 else 0
    let f : RightOreExtension (RingEquiv.refl (ZMod 2)) 0 := pPoly 0 2 1 b
    IsTwoSidedMonic f ∧ f.natDegree = 2 ∧ Nontrivial (TwoSidedQuotient f) ∧
      derTrace (0 : RightSigmaDerivation (RingEquiv.refl (ZMod 2))) 2 1 b 1 = 1 ∧
      PaperLib.RingExtension.IsSeparable (baseHom f) := by
  intro b f
  have hp : Nat.Prime 2 := Nat.prime_two
  have hf : IsTwoSidedMonic f := by
    rw [isTwoSidedMonic_pPoly_iff hp 1 b]
    refine ⟨rfl, fun _ _ ↦ ⟨Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _, rfl⟩, fun α ↦ ?_⟩
    simp [mul_comm, Function.iterate_succ_apply']
  have hdeg : f.natDegree = 2 := by rw [natDegree_pPoly hp.one_lt 1 b]; norm_num
  have hnt : Nontrivial (TwoSidedQuotient f) :=
    ⟨⟨baseHom f 0, baseHom f 1, fun h ↦ zero_ne_one (baseHom_injective hf (by omega) h)⟩⟩
  have htr : derTrace (0 : RightSigmaDerivation (RingEquiv.refl (ZMod 2))) 2 1 b 1 = 1 := by
    rw [derTrace_of_tildeDer_eq_zero_of_pos hp.one_lt (by omega) b (tildeDer_one f)]; simp [b]
  have hsep : PaperLib.RingExtension.IsSeparable (baseHom f) :=
    (isSeparable_pPoly_iff_exists_derTrace_eq_one hp 1 b hf).mpr
      ⟨1, (PaperLib.RingExtension.centralizerSubring (baseHom f)).one_mem, htr⟩
  exact ⟨hf, hdeg, hnt, htr, hsep⟩

end Witness

end TauCeti.OreExtension
