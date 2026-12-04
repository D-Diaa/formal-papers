module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Upper-Triangular Parameterization and Radical Corank of Quadratic Forms

Coordinate parameterizations, hyperplane splitting, radical corank, and characteristic-free
orthogonal splitting for finite-dimensional quadratic forms, with emphasis on finite fields
(covering both characteristic `2` and odd characteristic).

## Main declarations

- `QuadraticForm.UpperTriIndex`, `QuadraticForm.card_upperTriIndex`:
  upper-triangular coordinate index set of cardinality `m * (m + 1) / 2`.
- `QuadraticForm.snocDecompEquiv`, `QuadraticForm.upperTriEquiv`:
  coordinate hyperplane decomposition on `Fin (m + 1) → R` and upper-triangular linear equivalence
  `(UpperTriIndex m → R) ≃ₗ[R] QuadraticForm R (Fin m → R)`.
- `QuadraticForm.finrank_quadraticForm_fin`, `QuadraticForm.card_quadraticForm_fin`,
  `QuadraticForm.natCard_quadraticForm_fin`: dimension and cardinality of
  `QuadraticForm R (Fin m → R)`.
- `QuadraticForm.quadRank`, `QuadraticForm.finrank_radical_add_quadRank`,
  `QuadraticForm.quadRank_le_finrank`, `QuadraticForm.quadRank_zero`,
  `QuadraticForm.quadRank_eq_zero_iff`, `QuadraticForm.quadRank_eq_of_isometryEquiv`:
  radical corank `Module.finrank K (V ⧸ Q.radical)` and its fundamental properties.
- `QuadraticForm.ker_polarBilin_eq_bot_of_even`,
  `QuadraticForm.quadRank_prod_of_ker_polarBilin_eq_bot`,
  `QuadraticForm.exists_ortho_split_of_odd`:
  characteristic-free polar nondegeneracy in even dimension and orthogonal line splitting in odd
  dimension over finite fields.
-/

public section

open Finset

namespace QuadraticForm

/-! ### 1. Upper-Triangular Parameterization and Coordinate Hyperplane Splitting -/

section Parameterization

/-- Index type `{p : Fin m × Fin m // p.1 ≤ p.2}` of upper-triangular pairs in `Fin m`. -/
abbrev UpperTriIndex (m : ℕ) : Type := {p : Fin m × Fin m // p.1 ≤ p.2}

private def upperTriSplitEquiv (m : ℕ) :
    UpperTriIndex m ⊕ Fin (m + 1) ≃ UpperTriIndex (m + 1) where
  toFun := Sum.elim (fun p ↦ ⟨⟨p.1.1.castSucc, p.1.2.castSucc⟩, p.2⟩)
    (fun i ↦ ⟨⟨i, Fin.last m⟩, Fin.le_last i⟩)
  invFun q :=
    if hj : q.1.2 = Fin.last m then Sum.inr q.1.1
    else
      have hj' : q.1.2.1 < m :=
        Nat.lt_of_le_of_ne (Fin.is_le q.1.2) (by simpa [Fin.ext_iff] using hj)
      Sum.inl ⟨⟨⟨q.1.1.1, lt_of_le_of_lt q.2 hj'⟩, ⟨q.1.2.1, hj'⟩⟩, q.2⟩
  left_inv := by
    rintro (⟨⟨i, j⟩, hij⟩ | i) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h
    · exact absurd h (Fin.castSucc_ne_last j)
    · rfl
    · rfl
    · exact absurd rfl h
  right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    dsimp only; split_ifs with hj
    · subst hj; rfl
    · ext <;> rfl

/-- The number of upper-triangular coordinate pairs in `Fin m` is `m * (m + 1) / 2`. -/
theorem card_upperTriIndex (m : ℕ) : Fintype.card (UpperTriIndex m) = m * (m + 1) / 2 := by
  induction m with
  | zero =>
    have : IsEmpty (UpperTriIndex 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ m ih =>
    rw [← Fintype.card_congr (upperTriSplitEquiv m), Fintype.card_sum, ih, Fintype.card_fin]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    have h1 : m * (m + 1) = 2 * k := by omega
    have h2 : (m + 1) * (m + 1 + 1) = 2 * (k + m + 1) := by nlinarith
    rw [h1, h2]; omega

private def snocZeroLinear (R : Type*) [CommSemiring R] (m : ℕ) :
    (Fin m → R) →ₗ[R] (Fin (m + 1) → R) where
  toFun y := Fin.snoc y 0
  map_add' y₁ y₂ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' r y := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private def initLinear (R : Type*) [CommSemiring R] (m : ℕ) :
    (Fin (m + 1) → R) →ₗ[R] (Fin m → R) where
  toFun := Fin.init
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma snocZeroLinear_apply {R : Type*} [CommSemiring R] {m : ℕ} (y : Fin m → R) :
    snocZeroLinear R m y = Fin.snoc y 0 := rfl

@[simp]
private lemma initLinear_apply {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin (m + 1) → R) :
    initLinear R m x = Fin.init x := rfl

private lemma snoc_eq_snocZeroLinear_add_single {R : Type*} [CommSemiring R] {m : ℕ}
    (y : Fin m → R) (z : R) :
    Fin.snoc y z =
      snocZeroLinear R m y + z • Pi.single (M := fun _ ↦ R) (Fin.last m) (1 : R) := by
  ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp) i

/-- Coordinate hyperplane decomposition of `QuadraticForm R (Fin (m + 1) → R)` into
`(Q₀, L, c)` where `Q (Fin.snoc y z) = Q₀ y + L y * z + c * z ^ 2`. -/
def snocDecompEquiv (R : Type*) [CommRing R] (m : ℕ) :
    QuadraticForm R (Fin (m + 1) → R) ≃ₗ[R]
      QuadraticForm R (Fin m → R) × ((Fin m → R) →ₗ[R] R) × R where
  toFun Q :=
    (Q.comp (snocZeroLinear R m),
      (Q.polarBilin (Pi.single (M := fun _ ↦ R) (Fin.last m) 1)).comp (snocZeroLinear R m),
      Q (Pi.single (M := fun _ ↦ R) (Fin.last m) 1))
  map_add' Q₁ Q₂ := by ext <;> simp [QuadraticMap.polar_add]
  map_smul' r Q := by ext <;> simp [QuadraticMap.polar_smul]
  invFun t :=
    t.1.comp (initLinear R m) +
      QuadraticMap.linMulLin (t.2.1.comp (initLinear R m)) (LinearMap.proj (Fin.last m)) +
      t.2.2 • QuadraticMap.proj (Fin.last m) (Fin.last m)
  left_inv Q := by
    ext x
    let u := snocZeroLinear R m (Fin.init x)
    let e : Fin (m + 1) → R := Pi.single (M := fun _ ↦ R) (Fin.last m) 1
    have hx : x = u + x (Fin.last m) • e := by
      rw [← snoc_eq_snocZeroLinear_add_single, Fin.snoc_init_self]
    have hadd := QuadraticMap.map_add Q u (x (Fin.last m) • e)
    rw [QuadraticMap.map_smul, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm,
      smul_eq_mul, smul_eq_mul] at hadd
    simp only [add_apply, QuadraticMap.comp_apply, QuadraticMap.linMulLin_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_apply, QuadraticMap.proj_apply,
      QuadraticMap.polarBilin_apply_apply, smul_eq_mul, initLinear_apply]
    calc Q u + QuadraticMap.polar Q e u * x (Fin.last m) + Q e * (x (Fin.last m) * x (Fin.last m))
      _ = Q u + x (Fin.last m) * x (Fin.last m) * Q e +
          x (Fin.last m) * QuadraticMap.polar Q e u := by ring
      _ = Q x := by rw [← hadd, ← hx]
  right_inv := fun ⟨Q₀, L, c⟩ ↦ by
    have he0 : Pi.single (M := fun _ ↦ R) (Fin.last m) (1 : R) =
        Fin.snoc (0 : Fin m → R) (1 : R) := by
      rw [snoc_eq_snocZeroLinear_add_single, map_zero, zero_add, one_smul]
    refine Prod.ext (by ext y; simp)
      (Prod.ext (LinearMap.ext fun y ↦ ?_) (by dsimp only; rw [he0]; simp))
    have hey : Pi.single (M := fun _ ↦ R) (Fin.last m) (1 : R) + snocZeroLinear R m y =
        Fin.snoc y (1 : R) := by
      rw [snoc_eq_snocZeroLinear_add_single, one_smul, add_comm (snocZeroLinear R m y)]
    simp only [LinearMap.comp_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    rw [hey, he0]
    simp only [add_apply, QuadraticMap.comp_apply, QuadraticMap.linMulLin_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_apply, QuadraticMap.proj_apply,
      smul_eq_mul, initLinear_apply, snocZeroLinear_apply, Fin.init_snoc, Fin.snoc_last, map_zero]
    ring

/-- Evaluation of `snocDecompEquiv.symm` on `Fin.snoc y z`. -/
@[simp, grind =]
theorem snocDecompEquiv_symm_apply_snoc {R : Type*} [CommRing R] {m : ℕ}
    (Q₀ : QuadraticForm R (Fin m → R)) (L : (Fin m → R) →ₗ[R] R) (c : R)
    (y : Fin m → R) (z : R) :
    (snocDecompEquiv R m).symm (Q₀, L, c) (Fin.snoc y z) = Q₀ y + L y * z + c * z ^ 2 := by
  simp [snocDecompEquiv, sq]

/-- First component of `snocDecompEquiv` evaluated at `y`. -/
@[simp, grind =]
theorem snocDecompEquiv_fst_apply {R : Type*} [CommRing R] {m : ℕ}
    (Q : QuadraticForm R (Fin (m + 1) → R)) (y : Fin m → R) :
    (snocDecompEquiv R m Q).1 y = Q (Fin.snoc y 0) := by
  simp [snocDecompEquiv]

private lemma sum_quadraticForm_apply {R : Type*} [CommSemiring R] {ι M : Type*}
    [AddCommMonoid M] [Module R M] (s : Finset ι) (f : ι → QuadraticForm R M) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum ({ toFun := fun Q ↦ Q x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    QuadraticForm R M →+ R) f s

private lemma quad_eq_sum_upperTri {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (Q : QuadraticForm R (Fin m → R)) (x : Fin m → R),
      Q x = ∑ p : UpperTriIndex m,
        (if p.1.1 = p.1.2 then Q (Pi.single (M := fun _ ↦ R) p.1.1 1)
          else QuadraticMap.polar Q
            (Pi.single (M := fun _ ↦ R) p.1.1 1) (Pi.single (M := fun _ ↦ R) p.1.2 1)) *
          x p.1.1 * x p.1.2
  | 0, Q, x => by
    have : IsEmpty (UpperTriIndex 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, Q, x => by
    rw [← (upperTriSplitEquiv m).sum_comp, Fintype.sum_sum_type]
    have hsn : ∀ k : Fin m, Fin.snoc (Pi.single (M := fun _ ↦ R) k (1 : R)) 0 =
        Pi.single (M := fun _ ↦ R) k.castSucc 1 := fun k ↦ by
      ext r; refine Fin.lastCases (by simp) (fun s ↦ by simp [Pi.single_apply, Fin.castSucc_inj]) r
    let t := snocDecompEquiv R m Q
    conv_lhs => rw [← (snocDecompEquiv R m).symm_apply_apply Q, ← Fin.snoc_init_self x,
      snocDecompEquiv_symm_apply_snoc]
    rw [quad_eq_sum_upperTri m t.1 (Fin.init x), add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
      have hadd : Fin.snoc (Pi.single (M := fun _ ↦ R) i (1 : R) +
          Pi.single (M := fun _ ↦ R) j 1) 0 =
          Pi.single (M := fun _ ↦ R) i.castSucc 1 + Pi.single (M := fun _ ↦ R) j.castSucc 1 := by
        rw [← snocZeroLinear_apply, map_add, snocZeroLinear_apply, snocZeroLinear_apply, hsn, hsn]
      simp [t, upperTriSplitEquiv, Fin.castSucc_inj, QuadraticMap.polar, snocDecompEquiv_fst_apply,
        hsn, hadd, Fin.init]
    · have hinr : ∀ i : Fin (m + 1), upperTriSplitEquiv m (Sum.inr i) =
          ⟨⟨i, Fin.last m⟩, Fin.le_last i⟩ := fun _ ↦ rfl
      rw [Fin.sum_univ_castSucc]
      simp only [hinr, Fin.castSucc_ne_last, ↓reduceIte]
      have hLy : t.2.1 (Fin.init x) = ∑ k : Fin m, x k.castSucc *
          QuadraticMap.polar Q (Pi.single (M := fun _ ↦ R) k.castSucc 1)
            (Pi.single (M := fun _ ↦ R) (Fin.last m) 1) := by
        have hx0 : Fin.init x = ∑ k : Fin m, x k.castSucc • Pi.single (M := fun _ ↦ R) k 1 := by
          ext k; simp [Finset.sum_apply, Pi.single_apply, Fin.init]
        rw [hx0, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.map_smul, smul_eq_mul]
        change x k.castSucc *
          QuadraticMap.polar Q (Pi.single (M := fun _ ↦ R) (Fin.last m) 1) (Fin.snoc _ 0) = _
        rw [hsn, QuadraticMap.polar_comm]
      rw [hLy, Finset.sum_mul]
      have hterm : ∑ k : Fin m, x k.castSucc *
          QuadraticMap.polar Q (Pi.single (M := fun _ ↦ R) k.castSucc 1)
            (Pi.single (M := fun _ ↦ R) (Fin.last m) 1) * x (Fin.last m) =
          ∑ k : Fin m, QuadraticMap.polar Q (Pi.single (M := fun _ ↦ R) k.castSucc 1)
            (Pi.single (M := fun _ ↦ R) (Fin.last m) 1) * x k.castSucc * x (Fin.last m) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm]
      change _ + Q (Pi.single (M := fun _ ↦ R) (Fin.last m) 1) * _ = _; ring

/-- Explicit `R`-linear equivalence between upper-triangular coefficient arrays
`UpperTriIndex m → R` and `QuadraticForm R (Fin m → R)`. -/
def upperTriEquiv (R : Type*) [CommRing R] (m : ℕ) :
    (UpperTriIndex m → R) ≃ₗ[R] QuadraticForm R (Fin m → R) where
  toFun c := ∑ p : UpperTriIndex m, c p • QuadraticMap.proj p.1.1 p.1.2
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]
  invFun Q p :=
    if p.1.1 = p.1.2 then Q (Pi.single (M := fun _ ↦ R) p.1.1 1)
    else QuadraticMap.polar Q
      (Pi.single (M := fun _ ↦ R) p.1.1 1) (Pi.single (M := fun _ ↦ R) p.1.2 1)
  left_inv c := by
    funext ⟨⟨i, j⟩, hij⟩
    let ei : Fin m → R := Pi.single (M := fun _ ↦ R) i 1
    let ej : Fin m → R := Pi.single (M := fun _ ↦ R) j 1
    have hev : ∀ v : Fin m → R, (∑ p : UpperTriIndex m, c p • QuadraticMap.proj p.1.1 p.1.2) v =
        ∑ p : UpperTriIndex m, c p * (v p.1.1 * v p.1.2) := fun v ↦ by
      rw [sum_quadraticForm_apply]; simp [smul_eq_mul]
    dsimp only; split_ifs with h
    · subst h
      rw [hev ei, Finset.sum_eq_single ⟨⟨i, i⟩, le_rfl⟩]
      · simp [ei]
      · intro ⟨⟨a, b⟩, _⟩ _ hne
        rcases not_and_or.mp (fun ⟨(ha : a = i), (hb : b = i)⟩ ↦
          hne (by subst ha hb; rfl)) with ha | hb <;>
          [simp [ei, Pi.single_apply, ha]; simp [ei, Pi.single_apply, hb]]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [QuadraticMap.polar]
      rw [hev (ei + ej), hev ei, hev ej, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hs : ∑ p : UpperTriIndex m, (c p * ((ei + ej) p.1.1 * (ei + ej) p.1.2) -
          c p * (ei p.1.1 * ei p.1.2) - c p * (ej p.1.1 * ej p.1.2)) =
          ∑ p : UpperTriIndex m, c p * (ei p.1.1 * ej p.1.2 + ej p.1.1 * ei p.1.2) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
      rw [hs, Finset.sum_eq_single ⟨⟨i, j⟩, hij⟩]
      · simp [ei, ej, Pi.single_eq_of_ne h]
      · intro ⟨⟨a, b⟩, hab⟩ _ hne
        have h1 : ei a * ej b = 0 := by
          rcases not_and_or.mp (fun ⟨(ha : a = i), (hb : b = j)⟩ ↦
            hne (by subst ha hb; rfl)) with ha | hb <;> [simp [ei, ha]; simp [ej, hb]]
        have h2 : ej a * ei b = 0 := by
          rcases not_and_or.mp (fun ⟨(ha : a = j), (hb : b = i)⟩ ↦ by
            subst ha hb; exact not_le_of_gt (lt_of_le_of_ne hij h) hab) with ha | hb <;>
            [simp [ej, ha]; simp [ei, hb]]
        simp [h1, h2]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  right_inv Q := by
    ext x; dsimp only; rw [sum_quadraticForm_apply]
    simp only [smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
    rw [quad_eq_sum_upperTri m Q x]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise evaluation of `upperTriEquiv`. -/
@[simp, grind =]
theorem upperTriEquiv_apply {R : Type*} [CommRing R] {m : ℕ}
    (c : UpperTriIndex m → R) (x : Fin m → R) :
    upperTriEquiv R m c x = ∑ p : UpperTriIndex m, c p * (x p.1.1 * x p.1.2) := by
  change (∑ p : UpperTriIndex m, c p • QuadraticMap.proj p.1.1 p.1.2) x = _
  rw [sum_quadraticForm_apply]; simp [smul_eq_mul]

/-- Evaluation of `(upperTriEquiv R m).symm` at an upper-triangular index pair `p`. -/
@[simp, grind =]
theorem upperTriEquiv_symm_apply {R : Type*} [CommRing R] {m : ℕ}
    (Q : QuadraticForm R (Fin m → R)) (p : UpperTriIndex m) :
    (upperTriEquiv R m).symm Q p =
      if p.1.1 = p.1.2 then Q (Pi.single (M := fun _ ↦ R) p.1.1 1)
      else QuadraticMap.polar Q
        (Pi.single (M := fun _ ↦ R) p.1.1 1) (Pi.single (M := fun _ ↦ R) p.1.2 1) := by
  rfl

/-- Scoped `Fintype` instance on `QuadraticForm R (Fin m → R)` via `upperTriEquiv`. -/
scoped instance instFintypeFin (R : Type*) [CommRing R] [Fintype R] (m : ℕ) :
    Fintype (QuadraticForm R (Fin m → R)) :=
  Fintype.ofEquiv (UpperTriIndex m → R) (upperTriEquiv R m).toEquiv

/-- Scoped `Finite` instance on `QuadraticForm R (Fin m → R)`. -/
scoped instance instFiniteFin (R : Type*) [CommRing R] [Finite R] (m : ℕ) :
    Finite (QuadraticForm R (Fin m → R)) :=
  Finite.of_equiv (UpperTriIndex m → R) (upperTriEquiv R m).toEquiv

/-- Scoped `FiniteDimensional` instance on `QuadraticForm F (Fin m → F)` over a field `F`. -/
scoped instance instFiniteDimensionalFin (F : Type*) [Field F] (m : ℕ) :
    FiniteDimensional F (QuadraticForm F (Fin m → F)) :=
  Module.Finite.equiv (upperTriEquiv F m)

/-- The `F`-vector space dimension of `QuadraticForm F (Fin m → F)` is `m * (m + 1) / 2`. -/
@[simp]
theorem finrank_quadraticForm_fin (F : Type*) [Field F] (m : ℕ) :
    Module.finrank F (QuadraticForm F (Fin m → F)) = m * (m + 1) / 2 := by
  rw [← (upperTriEquiv F m).finrank_eq, Module.finrank_pi, card_upperTriIndex]

/-- The `Fintype.card` of `QuadraticForm R (Fin m → R)` equals `|R| ^ (m * (m + 1) / 2)`. -/
@[simp]
theorem card_quadraticForm_fin (R : Type*) [CommRing R] [Fintype R] (m : ℕ) :
    Fintype.card (QuadraticForm R (Fin m → R)) = Fintype.card R ^ (m * (m + 1) / 2) := by
  rw [← Fintype.card_congr (upperTriEquiv R m).toEquiv, Fintype.card_fun, card_upperTriIndex]

/-- The `Nat.card` of `QuadraticForm R (Fin m → R)` equals `|R| ^ (m * (m + 1) / 2)`. -/
theorem natCard_quadraticForm_fin (R : Type*) [CommRing R] [Fintype R] (m : ℕ) :
    Nat.card (QuadraticForm R (Fin m → R)) = Fintype.card R ^ (m * (m + 1) / 2) := by
  rw [Nat.card_eq_fintype_card, card_quadraticForm_fin]

end Parameterization

/-! ### 2. Radical Corank, Fiber Scaling, and Characteristic-Free Polar Splitting -/

section RadicalAndSplitting

/-- The radical corank `Module.finrank K (V ⧸ Q.radical)` of a quadratic form `Q`. -/
noncomputable def quadRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : ℕ :=
  Module.finrank K (V ⧸ Q.radical)

/-- Definitional unfolding of `QuadraticForm.quadRank`. -/
theorem quadRank_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) :
    quadRank Q = Module.finrank K (V ⧸ Q.radical) := by rfl

/-- Rank-nullity identity `finrank Q.radical + quadRank Q = finrank V`. -/
theorem finrank_radical_add_quadRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Module.finrank K Q.radical + quadRank Q = Module.finrank K V := by
  rw [add_comm, quadRank_def, Submodule.finrank_quotient_add_finrank]

/-- `quadRank Q` never exceeds the ambient dimension `Module.finrank K V`. -/
theorem quadRank_le_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) :
    quadRank Q ≤ Module.finrank K V := by
  have := finrank_radical_add_quadRank Q; omega

/-- The zero quadratic form has radical corank `0`. -/
@[simp, grind =]
theorem quadRank_zero (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    quadRank (0 : QuadraticForm K V) = 0 := by
  have htop : (0 : QuadraticForm K V).radical = ⊤ := by ext x; simp [QuadraticMap.mem_radical_iff']
  rw [quadRank_def, htop]; exact Module.finrank_zero_of_subsingleton

/-- Over a finite-dimensional vector space, `quadRank Q = 0` if and only if `Q = 0`. -/
@[simp, grind =]
theorem quadRank_eq_zero_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} :
    quadRank Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quadRank_zero K V⟩
  have hrad : Q.radical = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have := finrank_radical_add_quadRank Q; omega)
  ext x; exact (QuadraticMap.mem_radical_iff'.mp (hrad ▸ Submodule.mem_top : x ∈ Q.radical)).1

/-- Isometric quadratic forms have equal radical corank. -/
theorem quadRank_eq_of_isometryEquiv {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) :
    quadRank Q₁ = quadRank Q₂ :=
  (QuadraticMap.IsometryEquiv.quotientRadical e).toLinearEquiv.finrank_eq

/-- Taking an orthogonal product with a zero quadratic form preserves radical corank. -/
theorem quadRank_zero_prod {K W U : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] (P : QuadraticForm K U) :
    quadRank ((0 : QuadraticForm K W).prod P) = quadRank P := by
  have hsum := finrank_radical_add_quadRank ((0 : QuadraticForm K W).prod P)
  have hsumP := finrank_radical_add_quadRank P
  have hrad0 : ((0 : QuadraticForm K W).prod P).radical = (⊤ : Submodule K W).prod P.radical :=
    QuadraticMap.radical_zero_prod P
  have hdimr : Module.finrank K ((0 : QuadraticForm K W).prod P).radical =
      Module.finrank K W + Module.finrank K P.radical := by
    let ψ : ((0 : QuadraticForm K W).prod P).radical ≃ₗ[K] W × P.radical :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, ((Submodule.ext_iff.mp hrad0 p.1).mp p.2).2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ ⟨(p.1, p.2.1), by rw [hrad0]; exact ⟨Submodule.mem_top, p.2.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [ψ.finrank_eq, Module.finrank_prod]
  rw [Module.finrank_prod, hdimr] at hsum
  omega

/-- The `Nat.card` of a finite-dimensional vector space over a finite field `F` is
`Fintype.card F ^ Module.finrank F V`. -/
theorem natCard_eq_card_pow_finrank (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Nat.card V = Fintype.card F ^ Module.finrank F V := by
  rw [Nat.card_congr (Module.finBasis F V).equivFun.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- Isometric quadratic forms have equal fiber cardinalities for every scalar value `a`. -/
theorem natCard_fiber_congr {F V₁ V₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}
    (e : Q₁.IsometryEquiv Q₂) (a : F) :
    Nat.card {x : V₁ // Q₁ x = a} = Nat.card {y : V₂ // Q₂ y = a} :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rwa [e.map_app]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rwa [e.symm.map_app]⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

/-- Fiber cardinality of an orthogonal product `(0 : QuadraticForm F W).prod Q` scales by
`Fintype.card F ^ Module.finrank F W`. -/
theorem natCard_fiber_zero_prod (F : Type*) [Field F] [Fintype F] {W U : Type*}
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] (Q : QuadraticForm F U) (a : F) :
    Nat.card {p : W × U // ((0 : QuadraticForm F W).prod Q) p = a} =
      Fintype.card F ^ Module.finrank F W * Nat.card {u : U // Q u = a} := by
  let e : {p : W × U // ((0 : QuadraticForm F W).prod Q) p = a} ≃ W × {u : U // Q u = a} :=
    { toFun := fun ⟨⟨w, u⟩, h⟩ ↦ ⟨w, ⟨u, by simpa [QuadraticMap.prod_apply] using h⟩⟩
      invFun := fun ⟨w, ⟨u, hu⟩⟩ ↦ ⟨⟨w, u⟩, by simpa [QuadraticMap.prod_apply] using hu⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_eq_card_pow_finrank F W]

/-- A nonzero scalar multiple `a • QuadraticMap.sq` on `F` has radical corank `1`. -/
theorem quadRank_smul_sq {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    quadRank (a • QuadraticMap.sq : QuadraticForm K K) = 1 := by
  have hrad : (a • QuadraticMap.sq : QuadraticForm K K).radical = ⊥ := by
    ext u; simp only [Submodule.mem_bot, QuadraticMap.mem_radical_iff', smul_apply,
      QuadraticMap.sq_apply, smul_eq_mul]
    exact ⟨fun ⟨hu, _⟩ ↦ eq_zero_of_pow_eq_zero (n := 2)
      (by rw [sq]; exact (mul_eq_zero.mp hu).resolve_left ha), fun hu ↦ by subst hu; simp⟩
  have hsum := finrank_radical_add_quadRank (a • QuadraticMap.sq : QuadraticForm K K)
  rw [hrad, finrank_bot, Module.finrank_self] at hsum; omega

/-- A nonzero scalar multiple `a • QuadraticMap.sq` on `K` has zero-fiber cardinality `1`. -/
theorem natCard_zero_smul_sq {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    Nat.card {u : K // (a • QuadraticMap.sq : QuadraticForm K K) u = 0} = 1 := by
  have : Unique {u : K // (a • QuadraticMap.sq : QuadraticForm K K) u = 0} :=
    { default := ⟨0, by simp⟩
      uniq := fun ⟨u, hu⟩ ↦ Subtype.ext <| eq_zero_of_pow_eq_zero (n := 2) <| by
        rw [sq]; exact (mul_eq_zero.mp (by simpa [smul_eq_mul] using hu)).resolve_left ha }
  exact Nat.card_unique

private lemma sq_surjective_of_two_eq_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) = 0) : Function.Surjective (fun x : F ↦ x ^ 2) :=
  Finite.injective_iff_surjective.mp fun x y (hxy : x ^ 2 = y ^ 2) ↦
    sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hxy + (y - x) * y * h2)

private lemma mem_radical_of_mem_ker_polarBilin {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] {Q : QuadraticForm F U} {u : U}
    (hker : u ∈ Q.polarBilin.ker) (hQu : Q u = 0) : u ∈ Q.radical := by
  rw [QuadraticMap.mem_radical_iff']
  refine ⟨hQu, fun n ↦ ?_⟩
  have hpol : QuadraticMap.polar Q u n = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, LinearMap.mem_ker.mp hker, LinearMap.zero_apply]
  rw [QuadraticMap.map_add Q u n, hQu, hpol, zero_add, add_zero]

private lemma two_eq_zero_of_ker_polarBilin_ne_bot {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (hQ : Q.radical = ⊥) (hker : Q.polarBilin.ker ≠ ⊥) : (2 : F) = 0 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  by_contra h2
  have hpol : QuadraticMap.polar Q v v = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, LinearMap.mem_ker.mp hv_mem, LinearMap.zero_apply]
  rw [QuadraticMap.polar_self, two_nsmul, ← two_mul] at hpol
  exact hv_ne (by
    simpa [hQ] using
      mem_radical_of_mem_ker_polarBilin hv_mem ((mul_eq_zero.mp hpol).resolve_left h2))

private lemma finrank_ker_polarBilin_le_one {F U : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (hQ : Q.radical = ⊥) : Module.finrank F Q.polarBilin.ker ≤ 1 := by
  by_cases hker : Q.polarBilin.ker = ⊥
  · rw [hker, finrank_bot]; omega
  · have h2 := two_eq_zero_of_ker_polarBilin_ne_bot hQ hker
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hQv : Q v ≠ 0 := fun h0 ↦
      hv_ne (by simpa [hQ] using mem_radical_of_mem_ker_polarBilin hv_mem h0)
    have hle : Q.polarBilin.ker ≤ F ∙ v := fun u hu ↦ by
      obtain ⟨c, hc : c ^ 2 = Q u * (Q v)⁻¹⟩ := sq_surjective_of_two_eq_zero h2 (Q u * (Q v)⁻¹)
      have hw_ker := Submodule.add_mem _ hu (Submodule.smul_mem _ c hv_mem)
      have hpol : QuadraticMap.polar Q u (c • v) = 0 := by
        rw [← QuadraticMap.polarBilin_apply_apply, LinearMap.mem_ker.mp hu, LinearMap.zero_apply]
      have hw_Q : Q (u + c • v) = 0 := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hpol, add_zero, smul_eq_mul, ← sq, hc,
          mul_assoc, inv_mul_cancel₀ hQv, mul_one, ← two_mul, h2, zero_mul]
      have hw0 : u + c • v = 0 := by
        simpa [hQ] using mem_radical_of_mem_ker_polarBilin hw_ker hw_Q
      rw [show u = (-c) • v by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw0]
      exact Submodule.smul_mem _ (-c) (Submodule.mem_span_singleton_self v)
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hv_ne).le

private lemma even_finrank_quotient_ker_polarBilin {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] (Q : QuadraticForm F U)
    (h2 : (2 : F) = 0) : Even (Module.finrank F (U ⧸ Q.polarBilin.ker)) := by
  let K₀ := Q.polarBilin.ker
  have hrefl : LinearMap.IsRefl Q.polarBilin := fun x y h ↦ by
    rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
  let B' : LinearMap.BilinForm F (U ⧸ K₀) := LinearMap.IsRefl.liftQ₂ Q.polarBilin K₀ hrefl le_rfl
  have halt : LinearMap.BilinForm.IsAlt B' := fun x ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K₀ x
    change Q.polarBilin u u = 0
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul, h2,
      zero_mul]
  have hsep : LinearMap.SeparatingLeft B' := fun x hx ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K₀ x
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]; ext y; exact hx (Submodule.Quotient.mk y)
  exact LinearMap.BilinForm.IsAlt.even_finrank halt ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K₀ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K₀ y
    change Q.polarBilin v u = 0
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
    exact hy (Submodule.Quotient.mk u)⟩

/-- Over a finite field `F` (of any characteristic), every nondegenerate quadratic form on an
even-dimensional space has trivial polar kernel. -/
theorem ker_polarBilin_eq_bot_of_even {F U : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {Q : QuadraticForm F U}
    (hQ : Q.radical = ⊥) (heven : Even (Module.finrank F U)) :
    Q.polarBilin.ker = ⊥ := by
  by_contra hker
  have h2 := two_eq_zero_of_ker_polarBilin_ne_bot hQ hker
  have hle := finrank_ker_polarBilin_le_one hQ
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hpos : 1 ≤ Module.finrank F Q.polarBilin.ker := by
    rw [← finrank_span_singleton (K := F) hv_ne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem v _).mpr hv_mem)
  obtain ⟨k₁, hk₁⟩ := even_finrank_quotient_ker_polarBilin Q h2
  obtain ⟨k₂, hk₂⟩ := heven
  have hsum := Submodule.finrank_quotient_add_finrank Q.polarBilin.ker
  omega

/-- If `Q₁` has trivial polar kernel, then `quadRank (Q₁.prod P) = finrank F U + quadRank P`. -/
theorem quadRank_prod_of_ker_polarBilin_eq_bot {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q₁ : QuadraticForm F U} (hker : Q₁.polarBilin.ker = ⊥) (P : QuadraticForm F V) :
    quadRank (Q₁.prod P) = Module.finrank F U + quadRank P := by
  have hrad : ∀ (u : U) (v : V), (u, v) ∈ (Q₁.prod P).radical ↔ u = 0 ∧ v ∈ P.radical := by
    intro u v
    simp only [QuadraticMap.mem_radical_iff', QuadraticMap.prod_apply]
    refine ⟨fun ⟨huv, hpol⟩ ↦ ?_, fun ⟨hu0, hv0, hvp⟩ ↦ ?_⟩
    · have hu0 : u = 0 := by
        have hmem : u ∈ Q₁.polarBilin.ker := LinearMap.mem_ker.mpr <| LinearMap.ext fun u' ↦ by
          have hp := hpol (u', 0)
          simp only [Prod.fst_add, Prod.snd_add, add_zero, QuadraticMap.map_zero] at hp
          change QuadraticMap.polar Q₁ u u' = 0
          rw [QuadraticMap.polar]
          linear_combination hp - huv
        rwa [hker, Submodule.mem_bot] at hmem
      subst hu0
      simp only [QuadraticMap.map_zero, zero_add] at huv
      exact ⟨rfl, huv, fun v' ↦ by simpa using hpol (0, v')⟩
    · subst hu0
      exact ⟨by simp [hv0],
        fun ⟨u', v'⟩ ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; simp [hvp v']⟩
  have hsum := finrank_radical_add_quadRank (Q₁.prod P)
  have hsumP := finrank_radical_add_quadRank P
  have hrad_dim : Module.finrank F (Q₁.prod P).radical = Module.finrank F P.radical := by
    let ψ : (Q₁.prod P).radical ≃ₗ[F] P.radical :=
      { toFun := fun p ↦ ⟨p.1.2, ((hrad p.1.1 p.1.2).mp p.2).2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun q ↦ ⟨(0, q.1), (hrad 0 q.1).mpr ⟨rfl, q.2⟩⟩
        left_inv := fun ⟨⟨u, v⟩, hp⟩ ↦ by obtain rfl : u = 0 := ((hrad u v).mp hp).1; rfl
        right_inv := fun _ ↦ rfl }
    exact ψ.finrank_eq
  rw [Module.finrank_prod, hrad_dim] at hsum
  omega

/-- Over a field `F` (of any characteristic), a nondegenerate quadratic form on a
`(2 * ℓ + 1)`-dimensional space splits orthogonally as `(Q.restrict U₀).prod (a • QuadraticMap.sq)`
with `a ≠ 0`, `finrank F U₀ = 2 * ℓ`, and `(Q.restrict U₀).radical = ⊥`. -/
theorem exists_ortho_split_of_odd {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {Q : QuadraticForm F U}
    (hQ : Q.radical = ⊥) {ℓ : ℕ} (hodd : Module.finrank F U = 2 * ℓ + 1) :
    ∃ (U₀ : Submodule F U) (a : F), a ≠ 0 ∧ Module.finrank F U₀ = 2 * ℓ ∧
      (Q.restrict U₀).radical = ⊥ ∧
      Nonempty (((Q.restrict U₀).prod (a • QuadraticMap.sq)).IsometryEquiv Q) := by
  have hex : ∃ (e : U) (U₀ : Submodule F U),
      Q e ≠ 0 ∧ IsCompl U₀ (F ∙ e) ∧ ∀ u ∈ U₀, QuadraticMap.polar Q u e = 0 := by
    by_cases hker : Q.polarBilin.ker = ⊥
    · have h2 : (2 : F) ≠ 0 := fun h20 ↦ by
        obtain ⟨k, hk⟩ := even_finrank_quotient_ker_polarBilin Q h20
        have hsum := Submodule.finrank_quotient_add_finrank Q.polarBilin.ker
        rw [hk, hker, finrank_bot, hodd] at hsum; omega
      obtain ⟨e, heQ⟩ : ∃ e : U, Q e ≠ 0 := by
        by_contra hall; push Not at hall
        have htop : Q.radical = ⊤ := by
          rw [show Q = 0 by ext x; exact hall x]; ext x; simp [QuadraticMap.mem_radical_iff']
        have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
        exact bot_ne_top (hQ.symm.trans htop)
      have hpee : QuadraticMap.polar Q e e ≠ 0 := by
        rw [QuadraticMap.polar_self, two_nsmul, ← two_mul]; exact mul_ne_zero h2 heQ
      let U₀ := LinearMap.ker (Q.polarBilin e)
      refine ⟨e, U₀, heQ, IsCompl.of_eq ?_ ?_, fun u hu ↦ ?_⟩
      · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_span_singleton]
        refine ⟨fun ⟨hxU, c, hc⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨map_zero _, 0, zero_smul _ _⟩⟩
        subst hc
        have hc0 : c * QuadraticMap.polar Q e e = 0 := by
          simpa [QuadraticMap.polar_smul_right, smul_eq_mul] using LinearMap.mem_ker.mp hxU
        rw [(mul_eq_zero.mp hc0).resolve_right hpee, zero_smul]
      · rw [eq_top_iff]; intro x _
        set c := QuadraticMap.polar Q e x * (QuadraticMap.polar Q e e)⁻¹
        have hx₀ : x - c • e ∈ U₀ := by
          rw [LinearMap.mem_ker, map_sub, map_smul, QuadraticMap.polarBilin_apply_apply,
            QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
          dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hpee, mul_one, sub_self]
        rw [← sub_add_cancel x (c • e)]
        exact Submodule.add_mem_sup hx₀
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e))
      · rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
        exact LinearMap.mem_ker.mp hu
    · obtain ⟨e, he_mem, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have heQ : Q e ≠ 0 := fun h0 ↦
        he_ne (by simpa [hQ] using mem_radical_of_mem_ker_polarBilin he_mem h0)
      obtain ⟨U₀, hcompl⟩ := Submodule.exists_isCompl (F ∙ e)
      refine ⟨e, U₀, heQ, hcompl.symm, fun u _ ↦ ?_⟩
      rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply,
        LinearMap.mem_ker.mp he_mem, LinearMap.zero_apply]
  obtain ⟨e, U₀, heQ, hcompl, horth⟩ := hex
  have he_ne : e ≠ 0 := fun h0 ↦ heQ (by rw [h0, QuadraticMap.map_zero])
  have hdim : Module.finrank F U₀ = 2 * ℓ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [finrank_span_singleton he_ne] at hsum; omega
  have hrad : (Q.restrict U₀).radical = ⊥ := by
    ext ⟨u, hu⟩; simp only [Submodule.mem_bot]
    refine ⟨fun hmem ↦ Subtype.ext ?_, fun h0 ↦ by rw [h0]; exact zero_mem _⟩
    obtain ⟨hQu, hpolU⟩ := QuadraticMap.mem_radical_iff'.mp hmem
    have hmemU : u ∈ Q.radical := by
      rw [QuadraticMap.mem_radical_iff']
      refine ⟨hQu, fun x ↦ ?_⟩
      obtain ⟨u', hu', w, hw, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ U₀ ⊔ (F ∙ e))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have h1 : Q (u + u') = Q u' := hpolU ⟨u', hu'⟩
      rw [← add_assoc, QuadraticMap.map_add Q (u + u') (c • e), QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_right, horth u hu, smul_zero, zero_add, h1,
        ← QuadraticMap.map_add Q u' (c • e)]
    rwa [hQ, Submodule.mem_bot] at hmemU
  let φ : (U₀ × F) ≃ₗ[F] U :=
    (LinearEquiv.prodCongr (LinearEquiv.refl F U₀)
      (LinearEquiv.toSpanNonzeroSingleton F U e he_ne)).trans
      (Submodule.prodEquivOfIsCompl U₀ (F ∙ e) hcompl)
  refine ⟨U₀, Q e, heQ, hdim, hrad, ⟨{ toLinearEquiv := φ, map_app' := fun ⟨u, t⟩ ↦ ?_ }⟩⟩
  change Q ((u : U) + t • e) = Q u + Q e * (t * t)
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
    horth u u.2, smul_zero, add_zero, smul_eq_mul]; ring

end RadicalAndSplitting

end QuadraticForm
