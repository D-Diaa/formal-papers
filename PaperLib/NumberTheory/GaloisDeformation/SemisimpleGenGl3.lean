module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Semisimple Linear Span in Dimension Three and Subgroup Persistence

For a finite subgroup $H \le \mathrm{GL}_3(k)$ over a field $k$ of prime characteristic
$\ell \ge 7$, this module develops the $\ell'$-order semisimple subset $H^{\mathrm{ss}}_\ell$,
its $k$-linear span in $\mathrm{Mat}_{3 \times 3}(k)$, Vandermonde projector interpolation,
monomial matrix-unit generation, Clifford descent to $H_0 = \langle H^{\mathrm{ss}}_\ell \rangle
\trianglelefteq H$, trace-pairing weak adequacy, subgroup persistence along $\ell$-group kernels,
ground realizations over $\mathbb{Z}/7\mathbb{Z}$ and $\mathbb{Z}/11\mathbb{Z}$, and sharpness
counterexamples.

## Main Definitions

* `IsPrimeToCharOrder`, `coprimeFactor`, `semisimpleMatrices`, `semisimpleSpan`.
* `lagrangeProj`, `cyclePerm`, `semisimpleSubgroup`, `IsAbsIrreducible`, `groupMatrixSpan`.
* `IsTraceSeparating`, `diagMod7`, `monomialMod7`, `diagMod11`, `monomialMod11`, `prodRepMod7`,
  `sevenCharMod7`, `unipGenMod7`, `unipMod7`, `swap12Mod7`, `redMod7`, `diagSubMod7`.

## References

* R. Guralnick, F. Herzig, R. Taylor, and J. Thorne (2012), *J. Inst. Math. Jussieu* **11**,
  907--920, Def. A.1, Prop. A.6, and Thm. A.9.
* J. Thorne (2012), *J. Inst. Math. Jussieu* **11**, 855--920, Def. 2.1 and Lem. 2.3.
* J.-P. Serre (1994), *Invent. Math.* **116**, 513--530, Thm. 1.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SemisimpleGenGl3

open Matrix (diagonal single trace vecMulVec)
open Submodule (subset_span)
open Subgroup (subset_closure)

universe u

/-! ### 1. Prime-to-Characteristic Order, Jordan Power Extraction, and Semisimple Span -/

section SemisimpleCarrier
/-- Predicate that a monoid element `g` has positive finite order indivisible by `l`. -/
def IsPrimeToCharOrder (l : ℕ) {G : Type*} [Monoid G] (g : G) : Prop := 0 < orderOf g ∧ ¬ l ∣
    orderOf g
/-- Equivalence characterization of `IsPrimeToCharOrder`. -/
@[scoped simp] theorem isPrimeToCharOrder_iff {l : ℕ} {G : Type*} [Monoid G] {g : G} :
    IsPrimeToCharOrder l g ↔ 0 < orderOf g ∧ ¬ l ∣ orderOf g := Iff.rfl
/-- For prime `l`, the identity element `1` has prime-to-`l` order. -/
theorem isPrimeToCharOrder_one (l : ℕ) [Fact (Nat.Prime l)] {G : Type*} [Monoid G] :
    IsPrimeToCharOrder l (1 : G) := ⟨by simp, by simpa using (Fact.out : Nat.Prime l).not_dvd_one⟩
/-- Natural powers preserve `IsPrimeToCharOrder`. -/
theorem IsPrimeToCharOrder.pow {l : ℕ} {G : Type*} [Monoid G] {g : G} (hg : IsPrimeToCharOrder l g)
    (m : ℕ) : IsPrimeToCharOrder l (g ^ m) := ⟨orderOf_pos_iff.mpr (orderOf_pos_iff.mp hg.1).pow,
    fun hdvd ↦ hg.2 (dvd_trans hdvd (orderOf_pow_dvd m))⟩
/-- Equivalence of `IsPrimeToCharOrder` under group inversion. -/
@[scoped simp] theorem isPrimeToCharOrder_inv_iff {l : ℕ} {G : Type*} [Group G] {g : G} :
    IsPrimeToCharOrder l g⁻¹ ↔ IsPrimeToCharOrder l g := by simp [IsPrimeToCharOrder]
/-- Equivalence of `IsPrimeToCharOrder` under conjugation `x * g * x⁻¹`. -/
@[scoped simp] theorem isPrimeToCharOrder_conj_iff {l : ℕ} {G : Type*} [Group G] (x g : G) :
    IsPrimeToCharOrder l (x * g * x⁻¹) ↔ IsPrimeToCharOrder l g := by
  rw [IsPrimeToCharOrder, IsPrimeToCharOrder, show x * g * x⁻¹ = MulAut.conj x g from rfl,
    MulEquiv.orderOf_eq]
/-- Subgroup coercion preserves and reflects `IsPrimeToCharOrder`. -/
@[scoped simp] theorem isPrimeToCharOrder_coe_iff {l : ℕ} {G : Type*} [Group G] {H : Subgroup G} {h
    : H} : IsPrimeToCharOrder l (h : G) ↔ IsPrimeToCharOrder l h := by simp [IsPrimeToCharOrder]
/-- Any monoid homomorphism preserves `IsPrimeToCharOrder`. -/
theorem IsPrimeToCharOrder.map {l : ℕ} {G Q : Type*} [Monoid G] [Monoid Q] (φ : G →* Q) {g : G} (hg
    : IsPrimeToCharOrder l g) : IsPrimeToCharOrder l (φ g) := by
  have hfin : IsOfFinOrder (φ g) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf g, hg.1, by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
  exact ⟨orderOf_pos_iff.mpr hfin, fun hdvd ↦ hg.2 (dvd_trans hdvd (orderOf_map_dvd φ g))⟩
/-- Product of commuting elements of prime-to-`l` order has prime-to-`l` order for prime `l`. -/
theorem IsPrimeToCharOrder.mul_of_commute {l : ℕ} [Fact (Nat.Prime l)] {G : Type*} [Monoid G] {g h :
    G} (hg : IsPrimeToCharOrder l g) (hh : IsPrimeToCharOrder l h) (hcomm : Commute g h) :
    IsPrimeToCharOrder l (g * h) := by
  have hpow : (g * h) ^ (orderOf g * orderOf h) = 1 := by
    rw [hcomm.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm (orderOf g), pow_mul,
      pow_orderOf_eq_one, one_pow, one_mul]
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.mul_pos hg.1 hh.1, hpow⟩),
    fun hdvd ↦ ((Fact.out : Nat.Prime l).dvd_mul.mp
      (dvd_trans hdvd (orderOf_dvd_of_pow_eq_one hpow))).elim hg.2 hh.2⟩
/-- Chinese-remainder Bezout multiplier `b` satisfying `l ^ r * b ≡ 1 [MOD m]`. -/
def coprimeFactor (l r m : ℕ) (hcop : Nat.Coprime (l ^ r) m) : ℕ := if m ≤ 1 then 1 else
    (Nat.chineseRemainder hcop 0 1).val / l ^ r
/-- Congruence `l ^ r * coprimeFactor l r m hcop ≡ 1 [MOD m]`. -/
theorem mul_coprimeFactor_modEq_one {l r m : ℕ} (hcop : Nat.Coprime (l ^ r) m) : l ^ r *
    coprimeFactor l r m hcop ≡ 1 [MOD m] := by
  unfold coprimeFactor
  split_ifs with hm
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rw [(Nat.coprime_zero_right (l ^ r)).mp hcop, mul_one]
    · exact Nat.modEq_one
  · let cr := Nat.chineseRemainder hcop 0 1
    rw [Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp cr.2.1)]
    exact cr.2.2
/-- Coprimality and positivity of `coprimeFactor l r m hcop` when `0 < m`. -/
theorem coprime_coprimeFactor {l r m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (l ^ r) m) : Nat.Coprime
    (coprimeFactor l r m hcop) m ∧ 0 < coprimeFactor l r m hcop := by
  let b := coprimeFactor l r m hcop
  have hcop_b : Nat.Coprime b m := Nat.coprime_iff_gcd_eq_one.mpr <| by
    have hd_eq : (l ^ r * b) % b.gcd m = 1 % b.gcd m :=
      (mul_coprimeFactor_modEq_one hcop).of_dvd (Nat.gcd_dvd_right b m)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b m) (l ^ r))] at hd_eq
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero hd_eq.symm)
  refine ⟨hcop_b, ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm1
  · simp [← h1, coprimeFactor]
  · exact Nat.pos_of_ne_zero fun hb0 ↦ hm1.ne' ((Nat.coprime_zero_left m).mp (hb0 ▸ hcop_b))
/-- Explicit Jordan prime-to-`l` power extraction inside a subgroup `H`. -/
theorem jordan_power_extraction {l r m : ℕ} [Fact (Nat.Prime l)] {G : Type*} [Group G]
    (H : Subgroup G) {h : G} (hh : h ∈ H) (hm : 0 < m) (hcop : Nat.Coprime l m)
    (hord : orderOf h = l ^ r * m) :
    let b := coprimeFactor l r m (hcop.pow_left r)
    h ^ (l ^ r * b) ∈ H ∧ orderOf (h ^ (l ^ r * b)) = m ∧
      IsPrimeToCharOrder l (h ^ (l ^ r * b)) ∧ (h * (h ^ (l ^ r * b))⁻¹) ^ (l ^ r) = 1 := by
  let hcop_pow : Nat.Coprime (l ^ r) m := hcop.pow_left r
  let b := coprimeFactor l r m hcop_pow
  obtain ⟨hcop_b, hb_pos⟩ := coprime_coprimeFactor hm hcop_pow
  have hlr_pos : 0 < l ^ r := pow_pos (Fact.out : Nat.Prime l).pos r
  have hord_s : orderOf (h ^ (l ^ r * b)) = m := by
    rw [orderOf_pow' h (Nat.mul_ne_zero hlr_pos.ne' hb_pos.ne'), hord,
      Nat.gcd_mul_left (l ^ r) m b, hcop_b.symm.gcd_eq_one, mul_one, Nat.mul_div_right m hlr_pos]
  have hss : IsPrimeToCharOrder l (h ^ (l ^ r * b)) :=
    ⟨hord_s ▸ hm, hord_s ▸ (Fact.out : Nat.Prime l).coprime_iff_not_dvd.mp hcop⟩
  have hmod : (l ^ r * b) % m = 1 % m := mul_coprimeFactor_modEq_one hcop_pow
  have hpow_eq : (h ^ (l ^ r * b)) ^ (l ^ r) = h ^ (l ^ r) := by
    rw [← pow_mul, mul_comm (l ^ r * b) (l ^ r), ← pow_mod_orderOf h (l ^ r * (l ^ r * b)), hord,
      Nat.mul_mod_mul_left, hmod, ← Nat.mul_mod_mul_left, mul_one, ← hord, pow_mod_orderOf]
  have hcomm := (Commute.pow_right (Commute.refl h) (l ^ r * b)).inv_right
  exact ⟨H.pow_mem hh (l ^ r * b), hord_s, hss,
    by rw [hcomm.mul_pow, inv_pow, hpow_eq, mul_inv_cancel]⟩
/-- Canonical decomposition of a finite-order `g` into an `l'`-power and `l`-power cofactor. -/
theorem exists_commuting_semisimple_unipotent_pow (l : ℕ) [Fact (Nat.Prime l)]
    {G : Type*} [Group G] {g : G} (hg : IsOfFinOrder g) :
    let r := (orderOf g).factorization l
    let m := ordCompl[l] (orderOf g)
    ∃ b : ℕ, IsPrimeToCharOrder l (g ^ (l ^ r * b)) ∧
      orderOf (g ^ (l ^ r * b)) = m ∧ (g * (g ^ (l ^ r * b))⁻¹) ^ (l ^ r) = 1 := by
  have hne : orderOf g ≠ 0 := (orderOf_pos_iff.mpr hg).ne'
  let r := (orderOf g).factorization l
  let m := ordCompl[l] (orderOf g)
  have hcop : Nat.Coprime l m := Nat.coprime_ordCompl Fact.out hne
  have hord : orderOf g = l ^ r * m := (Nat.ordProj_mul_ordCompl_eq_self (orderOf g) l).symm
  have hext := jordan_power_extraction (⊤ : Subgroup G) (Subgroup.mem_top g) (Nat.ordCompl_pos l
    hne) hcop hord
  exact ⟨coprimeFactor l r m (hcop.pow_left r), hext.2.2.1, hext.2.1, hext.2.2.2⟩
/-- Underlying $3 \times 3$ matrices of elements of `H` of prime-to-`l` order. -/
def semisimpleMatrices {k : Type*} [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin 3) k)) : Set (Matrix
    (Fin 3) (Fin 3) k) :=
  {A | ∃ h ∈ H, IsPrimeToCharOrder l h ∧ h.val = A}
/-- Membership characterization for `semisimpleMatrices`. -/
@[scoped simp] theorem mem_semisimpleMatrices_iff {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL
    (Fin 3) k)} {A : Matrix (Fin 3) (Fin 3) k} : A ∈ semisimpleMatrices l H ↔ ∃ h ∈ H,
    IsPrimeToCharOrder l h ∧ h.val = A := Iff.rfl
/-- Characterization of `h.val ∈ semisimpleMatrices l H` for `h : GL (Fin 3) k`. -/
@[scoped simp] theorem val_mem_semisimpleMatrices_iff {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup
    (GL (Fin 3) k)} {h : GL (Fin 3) k} : h.val ∈ semisimpleMatrices l H ↔ h ∈ H ∧ IsPrimeToCharOrder
    l h :=
  ⟨fun ⟨_, hgH, hgss, hval⟩ ↦ Units.ext hval ▸ ⟨hgH, hgss⟩, fun ⟨hhH, hhss⟩ ↦ ⟨h, hhH, hhss, rfl⟩⟩
/-- The `k`-linear span $\mathrm{span}_k(H^{\mathrm{ss}}_l) \le \mathrm{Mat}_{3 \times 3}(k)$. -/
def semisimpleSpan (k : Type*) [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin 3) k)) : Submodule k
    (Matrix (Fin 3) (Fin 3) k) := Submodule.span k (semisimpleMatrices l H)
/-- For prime `l`, `1` lies in `semisimpleMatrices l H` and `semisimpleSpan k l H`. -/
theorem one_mem_semisimpleSpan (k : Type*) [CommRing k] (l : ℕ) [Fact (Nat.Prime l)] (H : Subgroup
    (GL (Fin 3) k)) : (1 : Matrix (Fin 3) (Fin 3) k) ∈ semisimpleMatrices l H ∧ (1 : Matrix (Fin 3)
    (Fin 3) k) ∈ semisimpleSpan k l H :=
  let h1 : (1 : Matrix (Fin 3) (Fin 3) k) ∈ semisimpleMatrices l H := ⟨1, H.one_mem,
    isPrimeToCharOrder_one l, rfl⟩
  ⟨h1, subset_span h1⟩
/-- Monotonicity of `semisimpleMatrices` and `semisimpleSpan` along subgroup inclusion. -/
theorem semisimpleSpan_mono (k : Type*) [CommRing k] (l : ℕ) {H₁ H₂ : Subgroup (GL (Fin 3) k)} (hle
    : H₁ ≤ H₂) : semisimpleMatrices l H₁ ⊆ semisimpleMatrices l H₂ ∧ semisimpleSpan k l H₁ ≤
    semisimpleSpan k l H₂ :=
  let hm : semisimpleMatrices l H₁ ⊆ semisimpleMatrices l H₂ := fun _ ⟨h, hh, hss, hval⟩ ↦ ⟨h, hle
    hh, hss, hval⟩
  ⟨hm, Submodule.span_mono hm⟩
/-- Natural powers preserve `semisimpleMatrices l H` and lie in `semisimpleSpan k l H`. -/
theorem pow_mem_semisimpleSpan {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL (Fin 3) k)} {A :
    Matrix (Fin 3) (Fin 3) k} (hA : A ∈ semisimpleMatrices l H) (m : ℕ) : A ^ m ∈ semisimpleMatrices
    l H ∧ A ^ m ∈ semisimpleSpan k l H := by
  rcases hA with ⟨h, hh, hss, rfl⟩
  have hm : h.val ^ m ∈ semisimpleMatrices l H := ⟨h ^ m, H.pow_mem hh m, hss.pow m,
    Units.val_pow_eq_pow_val h m⟩
  exact ⟨hm, subset_span hm⟩
/-- Two-sided `H`-conjugation invariance of `semisimpleSpan k l H`. -/
theorem conj_mem_semisimpleSpan {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL (Fin 3) k)} {x :
    GL (Fin 3) k} (hx : x ∈ H) {M : Matrix (Fin 3) (Fin 3) k} (hM : M ∈ semisimpleSpan k l H) :
    x.val * M * (x⁻¹).val ∈ semisimpleSpan k l H := by
  induction hM using Submodule.span_induction with
  | mem A hA =>
    rcases hA with ⟨h, hh, hss, rfl⟩
    exact subset_span ⟨x * h * x⁻¹, H.mul_mem (H.mul_mem hx hh) (H.inv_mem hx),
      (isPrimeToCharOrder_conj_iff x h).mpr hss, rfl⟩
  | zero => simp
  | add A B _ _ ihA ihB => simpa [mul_add, add_mul] using Submodule.add_mem _ ihA ihB
  | smul c A _ ihA => simpa [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c ihA
/-- Left multiplicative closure of `semisimpleSpan k l H` under `g ∈ H` preserving `l'`-orders. -/
theorem left_mul_mem_semisimpleSpan {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL (Fin 3) k)}
    {g : GL (Fin 3) k} (hg : g ∈ H) (hmult : ∀ h ∈ H, IsPrimeToCharOrder l h → IsPrimeToCharOrder l
    (g * h)) {M : Matrix (Fin 3) (Fin 3) k} (hM : M ∈ semisimpleSpan k l H) : g.val * M ∈
    semisimpleSpan k l H := by
  induction hM using Submodule.span_induction with
  | mem A hA =>
    rcases hA with ⟨h, hh, hss, rfl⟩
    exact subset_span ⟨g * h, H.mul_mem hg hh, hmult h hh hss, rfl⟩
  | zero => simp
  | add A B _ _ ihA ihB => exact (mul_add g.val A B).symm ▸ Submodule.add_mem _ ihA ihB
  | smul c A _ ihA => exact (Matrix.mul_smul g.val c A).symm ▸ Submodule.smul_mem _ c ihA
/-- Right multiplicative closure of `semisimpleSpan k l H` under `g ∈ H` preserving `l'`-orders. -/
theorem right_mul_mem_semisimpleSpan {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL (Fin 3) k)}
    {g : GL (Fin 3) k} (hg : g ∈ H) (hmult : ∀ h ∈ H, IsPrimeToCharOrder l h → IsPrimeToCharOrder l
    (h * g)) {M : Matrix (Fin 3) (Fin 3) k} (hM : M ∈ semisimpleSpan k l H) : M * g.val ∈
    semisimpleSpan k l H := by
  induction hM using Submodule.span_induction with
  | mem A hA =>
    rcases hA with ⟨h, hh, hss, rfl⟩
    exact subset_span ⟨h * g, H.mul_mem hh hg, hmult h hh hss, rfl⟩
  | zero => simp
  | add A B _ _ ihA ihB => exact (add_mul A B g.val).symm ▸ Submodule.add_mem _ ihA ihB
  | smul c A _ ihA => exact (Matrix.smul_mul c A g.val).symm ▸ Submodule.smul_mem _ c ihA
/-- Two-sided multiplicative closure of `semisimpleSpan k l H` when `¬ l ∣ Nat.card H`. -/
theorem mul_mem_semisimpleSpan_of_not_dvd_card {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL
    (Fin 3) k)} [Finite H] (hcard : ¬ l ∣ Nat.card H) {g : GL (Fin 3) k} (hg : g.val ∈
    semisimpleMatrices l H) {M : Matrix (Fin 3) (Fin 3) k} (hM : M ∈ semisimpleSpan k l H) : g.val *
    M ∈ semisimpleSpan k l H ∧ M * g.val ∈ semisimpleSpan k l H := by
  have hall : ∀ x ∈ H, IsPrimeToCharOrder l x := fun x hx ↦ by
    let xH : H := ⟨x, hx⟩
    change IsPrimeToCharOrder l (xH : GL (Fin 3) k)
    rw [isPrimeToCharOrder_coe_iff]
    exact ⟨orderOf_pos xH, fun hdvd ↦ hcard (dvd_trans hdvd (orderOf_dvd_natCard xH))⟩
  have hgH : g ∈ H := (val_mem_semisimpleMatrices_iff.mp hg).1
  exact ⟨left_mul_mem_semisimpleSpan hgH (fun h hh _ ↦ hall (g * h) (H.mul_mem hgH hh)) hM,
    right_mul_mem_semisimpleSpan hgH (fun h hh _ ↦ hall (h * g) (H.mul_mem hh hgH)) hM⟩
end SemisimpleCarrier

/-! ### 2. Vandermonde Interpolation, Monomial Basis, and GHTT Proposition A.6 -/

section VandermondeAndPropA6
/-- The $k$-vector space $\mathrm{Mat}_{3 \times 3}(k)$ has dimension $9$. -/
@[scoped simp] theorem finrank_matrix_fin_three (k : Type*) [Field k] : Module.finrank k (Matrix
    (Fin 3) (Fin 3) k) = 9 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
/-- Quadratic Lagrange projector polynomial $L_i(\alpha, A)$ on $\mathrm{Mat}_{3 \times 3}(k)$. -/
noncomputable def lagrangeProj {k : Type*} [Field k] (α : Fin 3 → k) (i : Fin 3) (A : Matrix (Fin 3)
    (Fin 3) k) : Matrix (Fin 3) (Fin 3) k := ((α i - α (i + 1))⁻¹ • (A - α (i + 1) • (1 : Matrix
    (Fin 3) (Fin 3) k))) * ((α i - α (i + 2))⁻¹ • (A - α (i + 2) • (1 : Matrix (Fin 3) (Fin 3) k)))
/-- Explicit quadratic expansion of `lagrangeProj α i A` in `{1, A, A ^ 2}`. -/
theorem lagrangeProj_eq_quadratic {k : Type*} [Field k] (α : Fin 3 → k) (i : Fin 3) (A : Matrix (Fin
    3) (Fin 3) k) : lagrangeProj α i A = ((α i - α (i + 1))⁻¹ * (α i - α (i + 2))⁻¹) • (A ^ 2 - (α
    (i + 1) + α (i + 2)) • A + (α (i + 1) * α (i + 2)) • 1) := by
  ext r c
  simp only [lagrangeProj, sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring
private theorem fin3_other_indices : ∀ {r i : Fin 3}, r ≠ i → r = i + 1 ∨ r = i + 2 := by decide
/-- Vandermonde rank-$1$ idempotent interpolation `lagrangeProj α i (diagonal α) = single i i 1`. -/
theorem lagrangeProj_diagonal {k : Type*} [Field k] {α : Fin 3 → k} (hα : ∀ a b : Fin 3, a ≠ b → α a
    - α b ≠ 0) (i : Fin 3) : lagrangeProj α i (diagonal α) = single i i 1 := by
  have hne1 : i ≠ i + 1 := match i with | 0 => by decide | 1 => by decide | 2 => by decide
  have hne2 : i ≠ i + 2 := match i with | 0 => by decide | 1 => by decide | 2 => by decide
  have hdiag (c : k) : diagonal α - c • (1 : Matrix (Fin 3) (Fin 3) k) = diagonal (α · - c) :=
    Matrix.ext fun r s ↦ by
      rcases eq_or_ne r s with rfl | hrs
      · simp
      · simp [hrs]
  unfold lagrangeProj
  rw [hdiag (α (i + 1)), hdiag (α (i + 2)), ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_mul_diagonal]
  ext r c
  rcases eq_or_ne r c with rfl | hrc
  · rw [Matrix.diagonal_apply_eq]
    rcases eq_or_ne r i with rfl | hri
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.single_apply_same]
      rw [inv_mul_cancel₀ (hα r _ hne1), inv_mul_cancel₀ (hα r _ hne2), mul_one]
    · rcases fin3_other_indices hri with rfl | rfl
      · simp [Ne.symm hri, Pi.smul_apply, smul_eq_mul]
      · simp [Ne.symm hri, Pi.smul_apply, smul_eq_mul]
  · rw [Matrix.diagonal_apply_ne _ hrc, Matrix.single_apply]
    exact (ite_eq_right_iff.mpr fun ⟨hr, hc⟩ ↦ False.elim (hrc (hr.symm.trans hc))).symm
/-- Diagonal matrix units `single i i 1` lie in `semisimpleSpan` for regular `d ∈ H^ss_l`. -/
theorem diag_single_mem_semisimpleSpan {k : Type*} [Field k] {l : ℕ} [Fact (Nat.Prime l)] {H :
    Subgroup (GL (Fin 3) k)} {d : GL (Fin 3) k} {α : Fin 3 → k} (hdH : d ∈ H) (hdss :
    IsPrimeToCharOrder l d) (hdval : d.val = diagonal α) (hα : ∀ a b : Fin 3, a ≠ b → α a - α b ≠ 0)
    (i : Fin 3) : single i i (1 : k) ∈ semisimpleSpan k l H := by
  rw [← lagrangeProj_diagonal hα i, ← hdval, lagrangeProj_eq_quadratic]
  have hd_mem : d.val ∈ semisimpleMatrices l H := val_mem_semisimpleMatrices_iff.mpr ⟨hdH, hdss⟩
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ (pow_mem_semisimpleSpan
    hd_mem 2).2 (Submodule.smul_mem _ _ (subset_span hd_mem))) (Submodule.smul_mem _ _
    (one_mem_semisimpleSpan k l H).2))
/-- Cyclic $3 \times 3$ permutation matrix $P_3 \in \mathrm{GL}_3(R)$ with $(P_3)_{r,c} = 1$. -/
def cyclePerm (R : Type*) [CommRing R] : GL (Fin 3) R where
  val := Matrix.of fun r c : Fin 3 ↦ if r = c + 1 then 1 else 0
  inv := Matrix.of fun r c : Fin 3 ↦ if c = r + 1 then 1 else 0
  val_inv := Matrix.ext fun r c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (r - 1) (Finset.mem_univ _) fun b _ hbr ↦ by
      simp [Matrix.of_apply, show r ≠ b + 1 from fun h ↦ hbr (eq_sub_iff_add_eq.mpr h.symm)]]
    simp only [Matrix.of_apply, sub_add_cancel, ite_true, one_mul]
    rcases eq_or_ne r c with rfl | hrc
    · simp
    · simp [Matrix.one_apply_ne hrc, Ne.symm hrc]
  inv_val := Matrix.ext fun r c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (r + 1) (Finset.mem_univ _)
      fun b _ hbr ↦ by simp [Matrix.of_apply, hbr]]
    simp only [Matrix.of_apply, ite_true, one_mul]
    rcases eq_or_ne r c with rfl | hrc
    · simp
    · simp [Matrix.one_apply_ne hrc, show r + 1 ≠ c + 1 from fun h ↦ hrc (add_right_cancel h)]
private theorem cyclePerm_pow_apply {R : Type*} [CommRing R] (n : ℕ) (r c : Fin 3) : ((cyclePerm R ^
    n).val) r c = if r = c + n • (1 : Fin 3) then (1 : R) else 0 := by
  induction n generalizing r c with
  | zero =>
    rw [pow_zero, Units.val_one, zero_nsmul, add_zero]
    rcases eq_or_ne r c with rfl | hrc
    · simp
    · simp [Matrix.one_apply_ne hrc, hrc]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem (c + 1)
      (Finset.mem_univ _) fun b _ hbc ↦ by simp [cyclePerm, Matrix.of_apply, hbc], ih r (c + 1)]
    simp only [cyclePerm, Matrix.of_apply, ite_true, mul_one]
    rw [show c + 1 + n • (1 : Fin 3) = c + (n + 1) • (1 : Fin 3) by
      rw [add_nsmul, one_nsmul, add_assoc, add_comm (1 : Fin 3)]]
/-- `cyclePerm R` has cube equal to `1` over any commutative ring `R`. -/
@[scoped simp] theorem cyclePerm_pow_three (R : Type*) [CommRing R] : cyclePerm R ^ 3 = 1 :=
  Units.ext <| Matrix.ext fun r c ↦ by
    rw [cyclePerm_pow_apply 3 r c, show 3 • (1 : Fin 3) = 0 from rfl, add_zero, Units.val_one]
    rcases eq_or_ne r c with rfl | hrc
    · simp
    · simp [Matrix.one_apply_ne hrc, hrc]
/-- Over a nontrivial ring, `cyclePerm R` has order `3`, hence prime-to-`l` for `l ≠ 3`. -/
theorem isPrimeToCharOrder_cyclePerm (R : Type*) [CommRing R] [Nontrivial R] {l : ℕ}
    [Fact (Nat.Prime l)] (hl3 : l ≠ 3) :
    orderOf (cyclePerm R) = 3 ∧ IsPrimeToCharOrder l (cyclePerm R) := by
  have hord : orderOf (cyclePerm R) = 3 :=
    @orderOf_eq_prime _ _ (cyclePerm R) 3 ⟨by decide⟩ (cyclePerm_pow_three R) fun h1 ↦ by
      have h10 := congr_arg (fun g : GL (Fin 3) R ↦ g.val 1 0) h1
      simp [cyclePerm] at h10
  have hl2 := (Fact.out : Nat.Prime l).two_le
  refine ⟨hord, ?_⟩
  rw [isPrimeToCharOrder_iff, hord]
  exact ⟨Nat.zero_lt_succ 2, fun hdvd ↦ by
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ 2) hdvd
    rcases (by omega : l = 2) with rfl
    omega⟩
private theorem cyclePerm_pow_mul_single {R : Type*} [CommRing R] (s j : Fin 3) : (cyclePerm R ^
    s.val).val * single j j (1 : R) = single (j + s) j (1 : R) := Matrix.ext fun r c ↦ by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    fun b _ hbj ↦ by simp [Ne.symm hbj], cyclePerm_pow_apply s.val r j,
    show s.val • (1 : Fin 3) = s from match s with | 0 => rfl | 1 => rfl | 2 => rfl]
  rcases eq_or_ne c j with rfl | hcj
  · simp only [Matrix.single_apply_same, mul_one, Matrix.single_apply, and_true]
    rcases eq_or_ne r (c + s) with rfl | hr
    · simp
    · simp [hr, Ne.symm hr]
  · simp [Ne.symm hcj]
/-- Matrix-unit transport identity $E_{i, j} = P_3^i E_{0, 0} P_3^{-j}$. -/
theorem cyclePerm_single_mul_inv (R : Type*) [CommRing R] (i j : Fin 3) : ((cyclePerm R ^ i.val).val
    * single 0 0 (1 : R)) * ((cyclePerm R ^ j.val)⁻¹).val = single i j (1 : R) := by
  have hinv_eq : (cyclePerm R ^ j.val)⁻¹ = cyclePerm R ^ (3 - j.val) :=
    mul_left_cancel (a := cyclePerm R ^ j.val) (by
      rw [mul_inv_cancel, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt), cyclePerm_pow_three])
  rw [cyclePerm_pow_mul_single i 0, zero_add, hinv_eq]
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)
    fun b _ hb0 ↦ by simp [Ne.symm hb0], cyclePerm_pow_apply (3 - j.val) 0 c,
    show (3 - j.val) • (1 : Fin 3) = -j from match j with | 0 => rfl | 1 => rfl | 2 => rfl]
  rcases eq_or_ne r i with rfl | hri
  · rcases eq_or_ne c j with rfl | hcj
    · simp
    · simp [show (0 : Fin 3) ≠ c + -j from fun h ↦ hcj (add_neg_eq_zero.mp h.symm), Ne.symm hcj]
  · simp [Ne.symm hri]
private theorem fin3_add_three_self : ∀ {s : Fin 3}, s ≠ 0 → ∀ c : Fin 3, c + s + s + s = c := by
  decide
private theorem cyclePerm_pow_mul_diagonal_cube {R : Type*} [CommRing R] {s : Fin 3} (hs : s ≠ 0) (β
    : Fin 3 → R) : ((cyclePerm R ^ s.val).val * diagonal β) ^ 3 = (β 0 * β 1 * β 2) • (1 : Matrix
    (Fin 3) (Fin 3) R) := by
  let M : Matrix (Fin 3) (Fin 3) R := (cyclePerm R ^ s.val).val * diagonal β
  have hcasts : s.val • (1 : Fin 3) = s := match s with | 0 => rfl | 1 => rfl | 2 => rfl
  have hM (r c : Fin 3) : M r c = if r = c + s then β c else 0 := by
    rw [show M r c = ((cyclePerm R ^ s.val).val * diagonal β) r c from rfl, Matrix.mul_diagonal,
      cyclePerm_pow_apply s.val r c, hcasts, ite_mul, one_mul, zero_mul]
  have hM2 (r c : Fin 3) : (M * M) r c = if r = c + s + s then β (c + s) * β c else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (c + s) (Finset.mem_univ _)
      fun b _ hb ↦ by simp [hM b c, hb], hM r (c + s), show M (c + s) c = β c by simp [hM],
      ite_mul, zero_mul]
  change M ^ 3 = (β 0 * β 1 * β 2) • (1 : Matrix (Fin 3) (Fin 3) R)
  rw [show M ^ 3 = M * (M * M) by rw [pow_succ, sq, mul_assoc]]
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (c + s + s) (Finset.mem_univ _)
    fun b _ hb ↦ by simp [hM2 b c, hb], hM r (c + s + s),
    show (M * M) (c + s + s) c = β (c + s) * β c by simp [hM2], fin3_add_three_self hs c]
  rcases eq_or_ne r c with rfl | hrc
  · simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact match s, r, hs with
      | 0, _, hs => absurd rfl hs
      | 1, 0, _ => (by ring : β 2 * (β 1 * β 0) = β 0 * β 1 * β 2)
      | 1, 1, _ => (by ring : β 0 * (β 2 * β 1) = β 0 * β 1 * β 2)
      | 1, 2, _ => (by ring : β 1 * (β 0 * β 2) = β 0 * β 1 * β 2)
      | 2, 0, _ => (by ring : β 1 * (β 2 * β 0) = β 0 * β 1 * β 2)
      | 2, 1, _ => (by ring : β 2 * (β 0 * β 1) = β 0 * β 1 * β 2)
      | 2, 2, _ => (by ring : β 0 * (β 1 * β 2) = β 0 * β 1 * β 2)
  · simp [hrc, Matrix.one_apply_ne hrc]
/-- Monomial products `cyclePerm k ^ s.val * d ^ r` have prime-to-`l` order for prime `l ≠ 3`. -/
theorem isPrimeToCharOrder_cyclePerm_mul_diag {k : Type*} [CommRing k] {l : ℕ} [Fact (Nat.Prime l)]
    (hl3 : l ≠ 3) {d : GL (Fin 3) k} {α : Fin 3 → k} (hdss : IsPrimeToCharOrder l d) (hdval : d.val
    = diagonal α) (s : Fin 3) (r : ℕ) : IsPrimeToCharOrder l (cyclePerm k ^ s.val * d ^ r) := by
  by_cases hs0 : s = 0
  · subst hs0
    simpa [pow_zero] using hdss.pow r
  · rcases subsingleton_or_nontrivial k with _ | _
    · rw [Subsingleton.elim (cyclePerm k ^ s.val * d ^ r) 1]
      exact isPrimeToCharOrder_one l
    · let m := orderOf d
      have hdiag_pow : ∀ t : ℕ, (d ^ t).val = diagonal (fun i ↦ α i ^ t) := fun t ↦ by
        rw [Units.val_pow_eq_pow_val, hdval, Matrix.diagonal_pow]
        rfl
      have hαr (i : Fin 3) : (α i ^ r) ^ m = 1 := by
        have hi := congr_arg (fun g : GL (Fin 3) k ↦ g.val i i) (pow_orderOf_eq_one d)
        rw [hdiag_pow m, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at hi
        rw [← pow_mul, mul_comm r m, pow_mul, hi, one_pow]
      have hpow3m : (cyclePerm k ^ s.val * d ^ r) ^ (3 * m) = 1 := Units.ext <| by
        rw [Units.val_pow_eq_pow_val, pow_mul, Units.val_mul, hdiag_pow r,
          cyclePerm_pow_mul_diagonal_cube hs0, smul_pow, one_pow, mul_pow, mul_pow,
          hαr 0, hαr 1, hαr 2, one_mul, one_mul, one_smul, Units.val_one]
      refine ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨3 * m, Nat.mul_pos (Nat.zero_lt_succ 2) hdss.1, hpow3m⟩), fun hdvd ↦ ?_⟩
      rcases (Fact.out : Nat.Prime l).dvd_mul.mp (dvd_trans hdvd (orderOf_dvd_of_pow_eq_one hpow3m))
        with hl_dvd_3 | hl_dvd_m
      · have hl2 := (Fact.out : Nat.Prime l).two_le
        have hle := Nat.le_of_dvd (Nat.zero_lt_succ 2) hl_dvd_3
        rcases (by omega : l = 2) with rfl
        omega
      · exact hdss.2 hl_dvd_m
/-- Every elementary matrix unit `single i j 1` lies in `semisimpleSpan k l H`. -/
theorem single_mem_semisimpleSpan_of_monomial {k : Type*} [Field k] {l : ℕ} [Fact (Nat.Prime l)]
    (hl3 : l ≠ 3) {H : Subgroup (GL (Fin 3) k)} {d : GL (Fin 3) k} {α : Fin 3 → k} (hdH : d ∈ H)
    (hdss : IsPrimeToCharOrder l d) (hdval : d.val = diagonal α) (hα : ∀ a b : Fin 3, a ≠ b → α a -
    α b ≠ 0) (hpH : cyclePerm k ∈ H) (i j : Fin 3) : single i j (1 : k) ∈ semisimpleSpan k l H := by
  let s : Fin 3 := i - j
  rw [← add_sub_cancel j i, ← cyclePerm_pow_mul_single s j, ← lagrangeProj_diagonal hα j, ← hdval,
    lagrangeProj_eq_quadratic, Matrix.mul_smul, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one]
  have hp_mem (r : ℕ) : (cyclePerm k ^ s.val).val * d.val ^ r ∈ semisimpleSpan k l H := by
    rw [← Units.val_pow_eq_pow_val d r, ← Units.val_mul]
    exact subset_span ⟨_, H.mul_mem (H.pow_mem hpH s.val) (H.pow_mem hdH r),
      isPrimeToCharOrder_cyclePerm_mul_diag hl3 hdss hdval s r, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ (hp_mem 2)
    (Submodule.smul_mem _ _ (by simpa using hp_mem 1)))
    (Submodule.smul_mem _ _ (by simpa using hp_mem 0)))
/-- Full $9$-dimensional matrix span from a regular `l'`-diagonal element and `cyclePerm k`. -/
theorem semisimpleSpan_eq_top_of_monomial {k : Type*} [Field k] {l : ℕ} [Fact (Nat.Prime l)] (hl3 :
    l ≠ 3) {H : Subgroup (GL (Fin 3) k)} {d : GL (Fin 3) k} {α : Fin 3 → k} (hdH : d ∈ H) (hdss :
    IsPrimeToCharOrder l d) (hdval : d.val = diagonal α) (hα : ∀ a b : Fin 3, a ≠ b → α a - α b ≠ 0)
    (hpH : cyclePerm k ∈ H) : semisimpleSpan k l H = ⊤ ∧ Module.finrank k (semisimpleSpan k l H) = 9
    := by
  have htop : semisimpleSpan k l H = ⊤ := eq_top_iff.mpr fun M _ ↦ by
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_
    rw [show single r c (M r c) = M r c • single r c (1 : k) from
      Matrix.ext fun _ _ ↦ by simp [Matrix.single_apply]]
    exact Submodule.smul_mem _ (M r c)
      (single_mem_semisimpleSpan_of_monomial hl3 hdH hdss hdval hα hpH r c)
  exact ⟨htop, by rw [htop, finrank_top, finrank_matrix_fin_three]⟩
/-- Normal subgroup $H_0 = \langle H^{\mathrm{ss}}_l \rangle \le H$ generated by `l'`-elements. -/
def semisimpleSubgroup {k : Type*} [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin 3) k)) : Subgroup H
    := Subgroup.closure {h : H | IsPrimeToCharOrder l h.1}
/-- Conjugation normality instance for `semisimpleSubgroup l H` inside `H`. -/
scoped instance instNormalSemisimpleSubgroup {k : Type*} [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin
    3) k)) : (semisimpleSubgroup l H).Normal :=
  ⟨fun n hn x ↦ ((Subgroup.closure_le _).mpr (fun h hh ↦ subset_closure <| by
    change IsPrimeToCharOrder l ((x * h * x⁻¹ : H) : GL (Fin 3) k)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (isPrimeToCharOrder_conj_iff x.1 h.1).mpr hh) :
    semisimpleSubgroup l H ≤ (semisimpleSubgroup l H).comap (MulAut.conj x).toMonoidHom) hn⟩
/-- For finite `H`, `H ⧸ semisimpleSubgroup l H` is an `l`-group of cardinality `l ^ a`. -/
theorem isPGroup_quotient_semisimpleSubgroup {k : Type*} [CommRing k] (l : ℕ) [Fact (Nat.Prime l)]
    (H : Subgroup (GL (Fin 3) k)) [Finite H] : IsPGroup l (H ⧸ semisimpleSubgroup l H) ∧ ∃ a : ℕ,
    Nat.card (H ⧸ semisimpleSubgroup l H) = l ^ a := by
  have hpG : IsPGroup l (H ⧸ semisimpleSubgroup l H) := fun q ↦ by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb_ss, _, hb_unip⟩ := exists_commuting_semisimple_unipotent_pow l
      (isOfFinOrder_of_finite h)
    let r := (orderOf h).factorization l
    have hs_mem : h ^ (l ^ r * b) ∈ semisimpleSubgroup l H :=
      subset_closure ((isPrimeToCharOrder_coe_iff (h := h ^ (l ^ r * b))).mpr hb_ss)
    have hq_eq : (QuotientGroup.mk h : H ⧸ semisimpleSubgroup l H) = QuotientGroup.mk (h * (h ^ (l ^
      r * b))⁻¹) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff _).mpr hs_mem,
        inv_one, mul_one]
    exact ⟨r, by rw [hq_eq, ← QuotientGroup.mk_pow, hb_unip, QuotientGroup.mk_one]⟩
  exact ⟨hpG, IsPGroup.iff_card.mp hpG⟩
/-- When `7 ≤ l`, the order of `H ⧸ semisimpleSubgroup l H` is coprime to `6`. -/
theorem coprime_card_quotient_six {k : Type*} [CommRing k] {l : ℕ} [Fact (Nat.Prime l)] (hl : 7 ≤ l)
    (H : Subgroup (GL (Fin 3) k)) [Finite H] : Nat.Coprime (Nat.card (H ⧸ semisimpleSubgroup l H))
    6 := by
  obtain ⟨a, ha⟩ := (isPGroup_quotient_semisimpleSubgroup l H).2
  rw [ha]
  refine Nat.Coprime.pow_left a ((Fact.out : Nat.Prime l).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
  exact absurd (Nat.le_of_dvd (Nat.zero_lt_succ 5) hdvd) (by omega)
/-- Absolute irreducibility of `H ≤ GL (Fin 3) k` across all field extensions `K / k`. -/
def IsAbsIrreducible {k : Type u} [CommRing k] (H : Subgroup (GL (Fin 3) k)) : Prop := ∀ (K : Type
    u) [Field K] [Algebra k K] (W : Submodule K (Fin 3 → K)), (∀ h ∈ H, ∀ v ∈ W, (h.val.map
    (algebraMap k K)).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Equivalence unfolding of `IsAbsIrreducible`. -/
@[scoped simp] theorem isAbsIrreducible_iff {k : Type u} [CommRing k] {H : Subgroup (GL (Fin 3) k)}
    : IsAbsIrreducible H ↔ ∀ (K : Type u) [Field K] [Algebra k K] (W : Submodule K (Fin 3 → K)), (∀
    h ∈ H, ∀ v ∈ W, (h.val.map (algebraMap k K)).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl
/-- Full `k`-linear span $\mathrm{span}_k \{ h.\mathrm{val} \mid h \in H \}$. -/
def groupMatrixSpan (k : Type*) [CommRing k] (H : Subgroup (GL (Fin 3) k)) : Submodule k (Matrix
    (Fin 3) (Fin 3) k) := Submodule.span k {A : Matrix (Fin 3) (Fin 3) k | ∃ h ∈ H, h.val = A}
/-- Inclusion `semisimpleSpan k l H ≤ groupMatrixSpan k H`. -/
theorem semisimpleSpan_le_groupMatrixSpan (k : Type*) [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin 3)
    k)) : semisimpleSpan k l H ≤ groupMatrixSpan k H := Submodule.span_mono fun _ ⟨h, hh, _, hval⟩ ↦
    ⟨h, hh, hval⟩
private theorem trace_single_mul {R : Type*} [CommRing R] (i j : Fin 3) (c : R) (X : Matrix (Fin 3)
    (Fin 3) R) : trace (single j i c * X) = c * X i j := by
  rw [Matrix.trace, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hrj ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hrj]]
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun b _ hbi ↦ by simp [Ne.symm hbi]]
  simp
private noncomputable def traceDualEquiv (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k ≃ₗ[k]
    Module.Dual k (Matrix (Fin 3) (Fin 3) k) := by
  let f : Matrix (Fin 3) (Fin 3) k →ₗ[k] Module.Dual k (Matrix (Fin 3) (Fin 3) k) :=
    { toFun := fun X ↦
        { toFun := fun M ↦ trace (M * X)
          map_add' := fun M N ↦ by rw [add_mul, Matrix.trace_add]
          map_smul' := fun c M ↦ by
            rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun X Y ↦ LinearMap.ext fun M ↦ by simp [mul_add]
      map_smul' := fun c X ↦ LinearMap.ext fun M ↦ by simp [smul_eq_mul] }
  have hinj : Function.Injective f := fun X Y hXY ↦ Matrix.ext fun i j ↦ by
    have hij : trace (single j i 1 * X) = trace (single j i 1 * Y) :=
      LinearMap.congr_fun hXY (single j i (1 : k))
    rwa [trace_single_mul, trace_single_mul, one_mul, one_mul] at hij
  exact LinearEquiv.ofBijective f ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩
private theorem exists_entry_ne_zero {R : Type*} [Zero R] {X : Matrix (Fin 3) (Fin 3) R}
    (hX : X ≠ 0) : ∃ i j : Fin 3, X i j ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hX (Matrix.ext hall)
private theorem submodule_eq_top_iff_trace {k : Type*} [Field k] (U : Submodule k (Matrix (Fin 3)
    (Fin 3) k)) : U = ⊤ ↔ ∀ X : Matrix (Fin 3) (Fin 3) k, X ≠ 0 → ∃ M ∈ U, trace (M * X) ≠ 0 := by
  refine ⟨fun hU X hX ↦ ?_, fun hsep ↦ ?_⟩
  · obtain ⟨i, j, hij⟩ := exists_entry_ne_zero hX
    exact ⟨single j i (1 : k), hU ▸ Submodule.mem_top, by rwa [trace_single_mul, one_mul]⟩
  · by_contra hne_top
    obtain ⟨φ, hφ_ne, hφ_van⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr
      hne_top) inferInstance
    obtain ⟨M, hMU, htr⟩ := hsep ((traceDualEquiv k).symm φ) fun hX0 ↦ hφ_ne <| by
      rw [← (traceDualEquiv k).apply_symm_apply φ, hX0, map_zero]
    have hmem : φ M ∈ U.map φ := Submodule.mem_map_of_mem hMU
    rw [hφ_van, Submodule.mem_bot] at hmem
    have htr_eq : trace (M * (traceDualEquiv k).symm φ) = φ M :=
      LinearMap.congr_fun ((traceDualEquiv k).apply_symm_apply φ) M
    exact htr (htr_eq.trans hmem)
private theorem groupMatrixSpan_eq_top_of_algClosure {k : Type u} [Field k] {H : Subgroup (GL (Fin
    3) k)} (hAlg : ∀ W : Submodule (AlgebraicClosure k) (Fin 3 → AlgebraicClosure k), (∀ h ∈ H, ∀ v
    ∈ W, (h.val.map (algebraMap k (AlgebraicClosure k))).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    groupMatrixSpan k H = ⊤ := by
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  let S_set : Set (Matrix (Fin 3) (Fin 3) K) := {B | ∃ h ∈ H, h.val.map ι = B}
  let S_alg : Subalgebra K (Matrix (Fin 3) (Fin 3) K) := Algebra.adjoin K S_set
  let e : Matrix (Fin 3) (Fin 3) K ≃ₐ[K] Module.End K (Fin 3 → K) := Matrix.toLinAlgEquiv'
  let S_end : Subalgebra K (Module.End K (Fin 3 → K)) := S_alg.map e.toAlgHom
  have : IsSimpleModule S_end (Fin 3 → K) := by
    rw [isSimpleModule_iff]
    refine ⟨fun U ↦ ?_⟩
    have hinv : ∀ h ∈ H, ∀ v ∈ U.restrictScalars K,
        (h.val.map ι).mulVec v ∈ U.restrictScalars K := fun h hh v hv ↦ by
      have heM : e (h.val.map ι) ∈ S_end := Subalgebra.mem_map.mpr ⟨h.val.map ι,
        Algebra.subset_adjoin ⟨h, hh, rfl⟩, rfl⟩
      have hsm := U.smul_mem ⟨e (h.val.map ι), heM⟩ hv
      change (Matrix.toLinAlgEquiv' (h.val.map ι)) v ∈ U at hsm
      rwa [Matrix.toLinAlgEquiv'_apply] at hsm
    rcases hAlg (U.restrictScalars K) hinv with hbot | htop
    · exact Or.inl (Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x)
    · exact Or.inr (Submodule.ext fun x ↦ SetLike.ext_iff.mp htop x)
  have hsurj : Function.Surjective (Algebra.lsmul K K (Fin 3 → K) : S_end →ₐ[K] Module.End K (Fin 3
    → K)) := Algebra.lsmul_surjective_of_forall_end_eq_smul fun g ↦
    let ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := S_end) (V :=
      Fin 3 → K) K).surjective g
    ⟨c, fun v ↦ by simpa [Module.algebraMap_end_apply] using (LinearMap.congr_fun hc v).symm⟩
  have hS_top : S_alg = ⊤ := eq_top_iff.mpr fun M _ ↦ by
    obtain ⟨⟨T, hT⟩, hTM⟩ := hsurj (e M)
    rw [show T = e M from hTM] at hT
    rcases Subalgebra.mem_map.mp hT with ⟨N, hN, hNM⟩
    exact e.injective hNM ▸ hN
  rw [submodule_eq_top_iff_trace]
  intro X hX
  by_contra hnone
  push Not at hnone
  obtain ⟨i, j, hij⟩ := exists_entry_ne_zero hX
  let S_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K S_set
  have h1_mem : (1 : Matrix (Fin 3) (Fin 3) K) ∈ S_sub :=
    subset_span ⟨1, H.one_mem, Matrix.map_one ι ι.map_zero ι.map_one⟩
  have hmul_mem : ∀ A ∈ S_sub, ∀ B ∈ S_sub, A * B ∈ S_sub := fun A hA ↦ by
    induction hA using Submodule.span_induction with
    | mem A₀ hA₀ =>
      rcases hA₀ with ⟨h₁, hh₁, rfl⟩
      intro B hB
      induction hB using Submodule.span_induction with
      | mem B₀ hB₀ =>
        rcases hB₀ with ⟨h₂, hh₂, rfl⟩
        refine subset_span ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, ?_⟩
        rw [Units.val_mul, Matrix.map_mul]
      | zero => simp
      | add C D _ _ ihC ihD => exact (mul_add _ C D).symm ▸ S_sub.add_mem ihC ihD
      | smul c C _ ihC => exact (Matrix.mul_smul _ c C).symm ▸ S_sub.smul_mem c ihC
    | zero => exact fun _ _ ↦ by simp
    | add C D _ _ ihC ihD =>
      exact fun B hB ↦ (add_mul C D B).symm ▸ S_sub.add_mem (ihC B hB) (ihD B hB)
    | smul c C _ ihC =>
      exact fun B hB ↦ (Matrix.smul_mul c C B).symm ▸ S_sub.smul_mem c (ihC B hB)
  have hadj_le : ∀ M ∈ S_alg, M ∈ S_sub := fun M hM ↦ by
    induction hM using Algebra.adjoin_induction with
    | mem M₀ hM₀ => exact subset_span hM₀
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact S_sub.smul_mem r h1_mem
    | add A B _ _ ihA ihB => exact S_sub.add_mem ihA ihB
    | mul A B _ _ ihA ihB => exact hmul_mem A ihA B ihB
  have htr_S : ∀ M ∈ S_sub, trace (M * X.map ι) = 0 := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem M₀ hM₀ =>
      rcases hM₀ with ⟨h, hh, rfl⟩
      have htr_map : trace (h.val.map ι * X.map ι) = ι (trace (h.val * X)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, map_sum,
          map_mul]
      rw [htr_map, hnone h.val (subset_span ⟨h, hh, rfl⟩), map_zero]
    | zero => rw [zero_mul, Matrix.trace_zero]
    | add A B _ _ ihA ihB => rw [add_mul, Matrix.trace_add, ihA, ihB, add_zero]
    | smul c A _ ihA => rw [Matrix.smul_mul, Matrix.trace_smul, ihA, smul_zero]
  have htop_mem : single j i (1 : K) ∈ S_alg := hS_top.symm ▸ trivial
  have htr0 := htr_S (single j i (1 : K)) (hadj_le _ htop_mem)
  rw [trace_single_mul, one_mul, Matrix.map_apply] at htr0
  exact hij ((RingHom.injective ι) (htr0.trans ι.map_zero.symm))
/-- Burnside characterization `IsAbsIrreducible H ↔ groupMatrixSpan k H = ⊤`. -/
theorem isAbsIrreducible_iff_groupMatrixSpan_eq_top {k : Type u} [Field k] (H : Subgroup (GL (Fin 3)
    k)) : IsAbsIrreducible H ↔ groupMatrixSpan k H = ⊤ := by
  refine ⟨fun hIrr ↦ groupMatrixSpan_eq_top_of_algClosure (hIrr (AlgebraicClosure k)), ?_⟩
  intro hSpan K _ _ W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    have hmap_invar : ∀ M ∈ groupMatrixSpan k H, ∀ u ∈ W,
        (M.map (algebraMap k K)).mulVec u ∈ W := fun M hM ↦ by
      induction hM using Submodule.span_induction with
      | mem _ hM₀ =>
        rcases hM₀ with ⟨h, hh, rfl⟩
        exact fun u hu ↦ hW h hh u hu
      | zero => exact fun _ _ ↦ by simp [Matrix.map_zero _ (map_zero _)]
      | add A B _ _ ihA ihB =>
        refine fun u hu ↦ ?_
        simpa [Matrix.map_add _ (map_add _), Matrix.add_mulVec] using
          W.add_mem (ihA u hu) (ihB u hu)
      | smul c A _ ihA =>
        refine fun u hu ↦ ?_
        have hsm : (c • A).map (algebraMap k K) = algebraMap k K c • A.map (algebraMap k K) :=
          Matrix.ext fun _ _ ↦ by simp [smul_eq_mul]
        simpa [hsm, Matrix.smul_mulVec] using W.smul_mem (algebraMap k K c) (ihA u hu)
    refine eq_top_iff.mpr fun w _ ↦ ?_
    rw [show w = ∑ i : Fin 3, w i • Pi.single i (1 : K) from
      funext fun r ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    refine W.sum_mem fun i _ ↦ W.smul_mem (w i) ?_
    have hEv_mem := hmap_invar (single i j₀ (1 : k)) (hSpan ▸ Submodule.mem_top) v hvW
    have hEv_eq : ((single i j₀ (1 : k)).map (algebraMap k K)).mulVec v =
        v j₀ • Pi.single i (1 : K) := funext fun r ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)
        fun b _ hbj ↦ by simp [Ne.symm hbj]]
      rcases eq_or_ne r i with rfl | hri
      · simp
      · simp [Ne.symm hri, hri]
    rw [hEv_eq] at hEv_mem
    simpa [smul_smul, inv_mul_cancel₀ hj₀] using W.smul_mem (v j₀)⁻¹ hEv_mem
private theorem weight_vectors_linearIndependent {K α : Type*} [Field K] {V : Type*} [AddCommGroup
    V] [Module K V] (ρ : α → V →ₗ[K] V) (s : Finset (α → K)) (w : (α → K) → V) (hw_ne : ∀ ψ ∈ s, w ψ
    ≠ 0) (hw_wt : ∀ ψ ∈ s, ∀ a : α, ρ a (w ψ) = ψ a • w ψ) : ∀ c : (α → K) → K, ∑ ψ ∈ s, c ψ • w ψ =
    0 → ∀ ψ ∈ s, c ψ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ ψ hψ ↦ False.elim (Finset.notMem_empty ψ hψ)
  | insert ψ₀ s₀ hnotmem ih =>
    intro c hsum
    rw [Finset.sum_insert hnotmem] at hsum
    have hcs₀ : ∀ ψ ∈ s₀, c ψ = 0 := fun ψ₁ hψ₁ ↦ by
      by_contra hc₁
      obtain ⟨a, ha⟩ := Function.ne_iff.mp (fun heq : ψ₁ = ψ₀ ↦ hnotmem (heq ▸ hψ₁))
      have hact : ρ a (c ψ₀ • w ψ₀ + ∑ ψ ∈ s₀, c ψ • w ψ) = 0 := by rw [hsum, map_zero]
      rw [map_add, map_smul, hw_wt ψ₀ (Finset.mem_insert_self ψ₀ s₀) a, map_sum,
        Finset.sum_congr rfl fun ψ hψ ↦ by
          rw [map_smul, hw_wt ψ (Finset.mem_insert_of_mem hψ) a, smul_smul], smul_smul] at hact
      have hscale : ψ₀ a • (c ψ₀ • w ψ₀ + ∑ ψ ∈ s₀, c ψ • w ψ) = 0 := by rw [hsum, smul_zero]
      rw [smul_add, smul_smul, mul_comm (ψ₀ a) (c ψ₀), Finset.smul_sum] at hscale
      have hdiff : ∑ ψ ∈ s₀, ((ψ a - ψ₀ a) * c ψ) • w ψ = 0 := by
        have hsub : (c ψ₀ * ψ₀ a) • w ψ₀ + ∑ ψ ∈ s₀, (c ψ * ψ a) • w ψ - ((c ψ₀ * ψ₀ a) • w ψ₀ + ∑ ψ
          ∈ s₀, ψ₀ a • c ψ • w ψ) = 0 := by rw [hact, hscale, sub_zero]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with ψ _
        rw [smul_smul, ← sub_smul]
        exact congr_arg (· • w ψ) (by ring)
      have hzero := ih (fun ψ hψ ↦ hw_ne ψ (Finset.mem_insert_of_mem hψ))
        (fun ψ hψ ↦ hw_wt ψ (Finset.mem_insert_of_mem hψ)) (fun ψ ↦ (ψ a - ψ₀ a) * c ψ) hdiff ψ₁ hψ₁
      exact hc₁ ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha))
    rw [Finset.sum_eq_zero fun ψ hψ ↦ by rw [hcs₀ ψ hψ, zero_smul], add_zero] at hsum
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hmem
    · exact (smul_eq_zero.mp hsum).resolve_right (hw_ne ψ (Finset.mem_insert_self ψ s₀))
    · exact hcs₀ ψ hmem
private def subgrpOfMulClosed {G : Type*} [Group G] [Finite G] (S : Set G) (h1 : (1 : G) ∈ S) (hmul
    : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S) : Subgroup G where
  carrier := S
  one_mem' := h1
  mul_mem' := hmul
  inv_mem' := fun {g} hg ↦ by
    have hpow : ∀ n : ℕ, g ^ n ∈ S := Nat.rec (by simpa using h1)
      fun n ih ↦ by simpa [pow_succ'] using hmul hg ih
    have hinv : g⁻¹ = g ^ (orderOf g - 1) := inv_eq_of_mul_eq_one_right <| by
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    exact hinv ▸ hpow (orderOf g - 1)
/-- **Clifford descent for $H_0 = \langle H^{\mathrm{ss}}_l \rangle \trianglelefteq H$**. -/
theorem isAbsIrreducible_semisimpleSubgroup {k : Type u} [Field k] {l : ℕ} [CharP k l] [Fact
    (Nat.Prime l)] (hl : 7 ≤ l) {H : Subgroup (GL (Fin 3) k)} [Finite H] (hIrr : IsAbsIrreducible
    H) : IsAbsIrreducible ((semisimpleSubgroup l H).map H.subtype) ∧ groupMatrixSpan k
    ((semisimpleSubgroup l H).map H.subtype) = ⊤ := by
  classical
  cases nonempty_fintype H
  let H₀ : Subgroup H := semisimpleSubgroup l H
  suffices hIrr₀ : IsAbsIrreducible (H₀.map H.subtype) by
    exact ⟨hIrr₀, (isAbsIrreducible_iff_groupMatrixSpan_eq_top _).mp hIrr₀⟩
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  have : CharP K l := charP_of_injective_algebraMap ι.injective l
  have hfinV : Module.finrank K (Fin 3 → K) = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  let ρ : Representation K H (Fin 3 → K) :=
    { toFun := fun g ↦ Matrix.mulVecLin (g.1.val.map ι)
      map_one' := LinearMap.ext fun v ↦ by simp [Matrix.map_one ι ι.map_zero ι.map_one]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ by
        change ((g₁ * g₂).1.val.map ι).mulVec v =
          (g₁.1.val.map ι).mulVec ((g₂.1.val.map ι).mulVec v)
        rw [Subgroup.coe_mul, Units.val_mul, Matrix.map_mul, Matrix.mulVec_mulVec] }
  have hρ_mul : ∀ (x y : H) (v : Fin 3 → K), ρ (x * y) v = ρ x (ρ y v) := fun x y v ↦
    LinearMap.congr_fun (ρ.map_mul x y) v
  have hρ_one : ∀ v : Fin 3 → K, ρ 1 v = v := fun v ↦ LinearMap.congr_fun ρ.map_one v
  have hρ_inv_l : ∀ (x : H) (v : Fin 3 → K), ρ x⁻¹ (ρ x v) = v := fun x v ↦ by
    rw [← hρ_mul, inv_mul_cancel, hρ_one]
  have hρ_inv_r : ∀ (x : H) (v : Fin 3 → K), ρ x (ρ x⁻¹ v) = v := fun x v ↦ by
    rw [← hρ_mul, mul_inv_cancel, hρ_one]
  have hV_H : ∀ U : Submodule K (Fin 3 → K), (∀ g : H, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := fun U
    hU ↦ hIrr K U fun h hh v hv ↦ hU ⟨h, hh⟩ v hv
  have hV_H₀ : ∀ U : Submodule K (Fin 3 → K), (∀ h₀ : H₀, ∀ v ∈ U, ρ h₀.1 v ∈ U) → U = ⊥ ∨ U = ⊤ :=
    by
    by_contra hnot
    push Not at hnot
    obtain ⟨U₀, hU₀_inv, hU₀_ne_bot, hU₀_ne_top⟩ := hnot
    have hex_line : ∃ L : Submodule K (Fin 3 → K), Module.finrank K L = 1 ∧ ∀ h₀ : H₀, ∀ v ∈ L, ρ
      h₀.1 v ∈ L := by
      have : Nontrivial U₀ := Submodule.nontrivial_iff_ne_bot.mpr hU₀_ne_bot
      have hpos : 0 < Module.finrank K U₀ := Module.finrank_pos
      have hlt_V := Submodule.finrank_lt hU₀_ne_top
      rw [hfinV] at hlt_V
      rcases (by omega : Module.finrank K U₀ = 1 ∨ Module.finrank K U₀ = 2) with h1 | h2
      · exact ⟨U₀, h1, hU₀_inv⟩
      · have hnot_H : ¬ ∀ g : H, ∀ v ∈ U₀, ρ g v ∈ U₀ := fun hH_inv ↦
          (hV_H U₀ hH_inv).elim hU₀_ne_bot hU₀_ne_top
        push Not at hnot_H
        obtain ⟨g, v_bad, hv_bad_mem, hv_bad_not⟩ := hnot_H
        let gU : Submodule K (Fin 3 → K) := U₀.map (ρ g)
        have hg_bij : Function.Bijective (ρ g) :=
          ⟨fun x y hxy ↦ by rw [← hρ_inv_l g x, hxy, hρ_inv_l], fun y ↦ ⟨ρ g⁻¹ y, hρ_inv_r g y⟩⟩
        have hfin_gU : Module.finrank K gU = 2 := h2 ▸ LinearEquiv.finrank_map_eq
          (LinearEquiv.ofBijective (ρ g) hg_bij) U₀
        have hgU_inv : ∀ h₀ : H₀, ∀ w ∈ gU, ρ h₀.1 w ∈ gU := fun h₀ w hw ↦ by
          rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
          have hconj_mem : g⁻¹ * h₀.1 * g ∈ H₀ := by
            simpa [mul_assoc] using (instNormalSemisimpleSubgroup l H).conj_mem _ h₀.2 g⁻¹
          refine Submodule.mem_map.mpr ⟨ρ (g⁻¹ * h₀.1 * g) u, hU₀_inv ⟨_, hconj_mem⟩ u hu, ?_⟩
          have hm : g * (g⁻¹ * h₀.1 * g) = h₀.1 * g := by group
          rw [← hρ_mul, hm, hρ_mul]
        have hsum_eq : Module.finrank K ↥(U₀ ⊔ gU) + Module.finrank K ↥(U₀ ⊓ gU) = 4 := by
          rw [Submodule.finrank_sup_add_finrank_inf_eq U₀ gU, h2, hfin_gU]
        have hsup_le := Submodule.finrank_le (U₀ ⊔ gU)
        rw [hfinV] at hsup_le
        have hinf_le := Submodule.finrank_mono (inf_le_right : U₀ ⊓ gU ≤ gU)
        rw [hfin_gU] at hinf_le
        have hL_lt : Module.finrank K ↥(U₀ ⊓ gU) < 2 := by
          by_contra hge2
          have hle_eq : U₀ ⊓ gU = gU := Submodule.eq_of_le_of_finrank_eq inf_le_right ((by omega : _
            = 2).trans hfin_gU.symm)
          exact hv_bad_not ((hle_eq ▸ inf_le_left : gU ≤ U₀) (Submodule.mem_map_of_mem hv_bad_mem))
        exact ⟨U₀ ⊓ gU, by omega, fun h₀ v hv ↦ ⟨hU₀_inv h₀ v hv.1, hgU_inv h₀ v hv.2⟩⟩
    obtain ⟨L, hL_dim, hL_inv⟩ := hex_line
    obtain ⟨v₀_sub, hv₀_sub_ne, hv₀_span⟩ := finrank_eq_one_iff'.mp hL_dim
    let v₀ : Fin 3 → K := v₀_sub.1
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀_sub_ne (Subtype.ext h0)
    have hex_char : ∀ h₀ : H₀, ∃ c : K, ρ h₀.1 v₀ = c • v₀ := fun h₀ ↦ by
      obtain ⟨c, hc⟩ := hv₀_span ⟨ρ h₀.1 v₀, hL_inv h₀ v₀ v₀_sub.2⟩
      exact ⟨c, (congr_arg Subtype.val hc).symm⟩
    let χ : H₀ → K := fun h₀ ↦ Classical.choose (hex_char h₀)
    have hχ_spec : ∀ h₀ : H₀, ρ h₀.1 v₀ = χ h₀ • v₀ := fun h₀ ↦ Classical.choose_spec (hex_char h₀)
    let weightSpace : (H₀ → K) → Submodule K (Fin 3 → K) := fun ψ ↦
      { carrier := {v : Fin 3 → K | ∀ h₀ : H₀, ρ h₀.1 v = ψ h₀ • v}
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun {x y} hx hy h₀ ↦
          (map_add (ρ h₀.1) x y).trans (by rw [hx h₀, hy h₀, smul_add])
        smul_mem' := fun c x hx h₀ ↦ (map_smul (ρ h₀.1) c x).trans (by rw [hx h₀, smul_comm]) }
    let conjChar : H → (H₀ → K) → (H₀ → K) := fun g ψ h₀ ↦
      ψ ⟨g⁻¹ * h₀.1 * g, by
        simpa [mul_assoc] using (instNormalSemisimpleSubgroup l H).conj_mem _ h₀.2 g⁻¹⟩
    have hmap_wt : ∀ (g : H) (ψ : H₀ → K) (v : Fin 3 → K),
        v ∈ weightSpace ψ → ρ g v ∈ weightSpace (conjChar g ψ) := fun g ψ v hv h₀ ↦ by
      have hm : h₀.1 * g = g * (g⁻¹ * h₀.1 * g) := by group
      have hstep := hv ⟨g⁻¹ * h₀.1 * g, by
        simpa [mul_assoc] using (instNormalSemisimpleSubgroup l H).conj_mem _ h₀.2 g⁻¹⟩
      rw [← hρ_mul, hm, hρ_mul, hstep, map_smul]
    have htriv_H₀ : ∀ (x : H₀) (ψ : H₀ → K), (∃ v ∈ weightSpace ψ, v ≠ 0) → conjChar x.1 ψ = ψ := by
      rintro x ψ ⟨v, hv_wt, hv_ne⟩
      funext h₀
      have hxv : ψ x ≠ 0 := fun h0 ↦ hv_ne <| by
        have hzv : ρ x.1 v = 0 := by rw [hv_wt x, h0, zero_smul]
        rw [← hρ_inv_l x.1 v, hzv, map_zero]
      have h1 : ρ (x.1 * (x.1⁻¹ * h₀.1 * x.1)) v = (ψ x * conjChar x.1 ψ h₀) • v := by
        rw [hρ_mul, hv_wt ⟨x.1⁻¹ * h₀.1 * x.1, (x⁻¹ * h₀ * x).2⟩, map_smul, hv_wt x, smul_smul,
          mul_comm]
      have h2 : ρ (x.1 * (x.1⁻¹ * h₀.1 * x.1)) v = (ψ h₀ * ψ x) • v := by
        rw [show x.1 * (x.1⁻¹ * h₀.1 * x.1) = h₀.1 * x.1 by group, hρ_mul, hv_wt x, map_smul,
          hv_wt h₀, smul_smul, mul_comm]
      exact mul_left_cancel₀ hxv ((smul_left_injective K hv_ne (h1.symm.trans h2)).trans (mul_comm _
        _))
    let _ : MulAction H (H₀ → K) :=
      { smul := conjChar
        one_smul := fun ψ ↦ funext fun _ ↦ congr_arg ψ (Subtype.ext (by group))
        mul_smul := fun _ _ ψ ↦ funext fun _ ↦ congr_arg ψ (Subtype.ext (by group)) }
    let O := MulAction.orbit H χ
    let _ : Fintype (MulAction.orbit H χ) :=
      Fintype.ofSurjective (fun g : H ↦ ⟨conjChar g χ, g, rfl⟩) fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩
    have horb_ne : ∀ ψ : H₀ → K, ψ ∈ O → ∃ v ∈ weightSpace ψ, v ≠ 0 := fun ψ hψ ↦ by
      rcases hψ with ⟨g, rfl⟩
      exact ⟨ρ g v₀, hmap_wt g χ v₀ hχ_spec, fun h0 ↦ hv₀_ne (by rw [← hρ_inv_l g v₀, h0,
        map_zero])⟩
    let wPick : (H₀ → K) → (Fin 3 → K) := fun ψ ↦ if hψ : ψ ∈ O then Classical.choose (horb_ne ψ hψ)
      else 0
    have hwPick_mem : ∀ ψ ∈ O, wPick ψ ∈ weightSpace ψ ∧ wPick ψ ≠ 0 := fun ψ hψ ↦ by
      simp only [wPick, hψ, ↓reduceDIte]
      exact Classical.choose_spec (horb_ne ψ hψ)
    have hcard_le3 : Fintype.card O ≤ 3 := by
      have hli : LinearIndependent K (fun x : O ↦ wPick x.1) := by
        rw [linearIndependent_iff']
        intro s_sub c_sub hsum_sub x hx
        let s_img : Finset (H₀ → K) := s_sub.image Subtype.val
        have hsum_img : ∑ ψ ∈ s_img, (if h : ψ ∈ O then c_sub ⟨ψ, h⟩ else 0) • wPick ψ = 0 := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
          convert hsum_sub using 2 with y _
          simp [y.2]
        have hz := weight_vectors_linearIndependent (fun h₀ : H₀ ↦ ρ h₀.1) s_img wPick
          (fun ψ hψ ↦ by
            rcases Finset.mem_image.mp hψ with ⟨y, _, rfl⟩
            exact (hwPick_mem y.1 y.2).2)
          (fun ψ hψ h₀ ↦ by
            rcases Finset.mem_image.mp hψ with ⟨y, _, rfl⟩
            exact (hwPick_mem y.1 y.2).1 h₀)
          _ hsum_img x.1 (Finset.mem_image_of_mem Subtype.val hx)
        simpa [x.2] using hz
      have hle := hli.fintype_card_le_finrank
      rwa [hfinV] at hle
    have hH₀_le_stab : H₀ ≤ MulAction.stabilizer H χ := fun x hx ↦ MulAction.mem_stabilizer_iff.mpr
      (htriv_H₀ ⟨x, hx⟩ χ ⟨v₀, hχ_spec, hv₀_ne⟩)
    have hdvd_index : Fintype.card O ∣ H₀.index := by
      have hmul_eq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := H) χ
      have hstab_dvd : Nat.card H₀ ∣ Nat.card (MulAction.stabilizer H χ) := Subgroup.card_dvd_of_le
        hH₀_le_stab
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hstab_dvd
      rcases hstab_dvd with ⟨c, hc⟩
      have hH_card : Fintype.card H = H₀.index * Fintype.card H₀ := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, mul_comm,
          Subgroup.card_mul_index]
      rw [hc, hH_card] at hmul_eq
      refine ⟨c, (Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := H₀)) ?_).symm⟩
      exact (by ring : Fintype.card O * c * Fintype.card H₀ = Fintype.card O * (Fintype.card H₀ *
        c)).trans hmul_eq
    obtain ⟨a, ha⟩ := (isPGroup_quotient_semisimpleSubgroup l H).2
    have hindex_eq : H₀.index = l ^ a := ha
    rw [hindex_eq] at hdvd_index
    obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd_index
    have horb_le1 : Fintype.card O ≤ 1 := by
      rcases eq_or_ne b 0 with rfl | hb_ne
      · rw [hb_eq, pow_zero]
      · have hl_pow : l ≤ l ^ b := le_self_pow₀ (by omega : 1 ≤ l) hb_ne
        omega
    have : Subsingleton O := Fintype.card_le_one_iff_subsingleton.mp horb_le1
    have hχ_fixed : ∀ g : H, conjChar g χ = χ := fun g ↦
      congr_arg Subtype.val (Subsingleton.elim (⟨conjChar g χ, ⟨g, rfl⟩⟩ : O)
        ⟨χ, MulAction.mem_orbit_self χ⟩)
    have hwt_H_inv : ∀ g : H, ∀ v ∈ weightSpace χ, ρ g v ∈ weightSpace χ := fun g v hv ↦ hχ_fixed g
      ▸ hmap_wt g χ v hv
    have hwt_ne_bot : weightSpace χ ≠ ⊥ := fun hbot ↦ hv₀_ne ((Submodule.mem_bot K).mp (hbot ▸
      hχ_spec))
    have hwt_top : weightSpace χ = ⊤ := (hV_H (weightSpace χ) hwt_H_inv).resolve_left hwt_ne_bot
    have hH₀_scalar : ∀ (h₀ : H₀) (v : Fin 3 → K), ρ h₀.1 v = χ h₀ • v := fun h₀ v ↦ (hwt_top.symm ▸
      Submodule.mem_top : v ∈ weightSpace χ) h₀
    let P : Sylow l H := default
    have hcop_idx : Nat.Coprime (P : Subgroup H).index (l ^ a) := (Fact.out : Nat.Prime
      l).coprime_pow_of_not_dvd P.not_dvd_index
    have hsup_top : (P : Subgroup H) ⊔ H₀ = ⊤ := Subgroup.index_eq_one.mp
      (Nat.eq_one_of_dvd_coprimes hcop_idx (Subgroup.index_dvd_of_le le_sup_left) (hindex_eq ▸
      Subgroup.index_dvd_of_le le_sup_right))
    let ρP : Representation K P (Fin 3 → K) := ρ.comp (P : Subgroup H).subtype
    have hP_pow : ∀ p : P, ∃ n : ℕ, ρP p ^ l ^ n = 1 := fun p ↦ by
      obtain ⟨n, hn⟩ := P.isPGroup p
      exact ⟨n, by rw [← map_pow, hn, map_one]⟩
    obtain ⟨v₁, hv₁_ne, hv₁_fix⟩ := Representation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one
      l ρP hP_pow
    let line₁ : Submodule K (Fin 3 → K) := K ∙ v₁
    let stabLine : Subgroup H := subgrpOfMulClosed {g : H | ∀ w ∈ line₁, ρ g w ∈ line₁} (fun w hw ↦
      (hρ_one w).symm ▸ hw) (fun {g₁ g₂} hg₁ hg₂ w hw ↦ (hρ_mul g₁ g₂ w).symm ▸ hg₁ _ (hg₂ w hw))
    have hP_le_stab : (P : Subgroup H) ≤ stabLine := fun g hg w hw ↦ by
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hfix_g : ρ g v₁ = v₁ := hv₁_fix ⟨g, hg⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hfix_g]⟩
    have hH₀_le_line : H₀ ≤ stabLine := fun g hg w hw ↦ by
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr
        ⟨c * χ ⟨g, hg⟩, by rw [map_smul, hH₀_scalar ⟨g, hg⟩ v₁, smul_smul]⟩
    have htop_le : (⊤ : Subgroup H) ≤ stabLine := hsup_top ▸ sup_le hP_le_stab hH₀_le_line
    have hline_ne_bot : line₁ ≠ ⊥ := fun hbot ↦ hv₁_ne ((Submodule.mem_bot K).mp (hbot ▸
      Submodule.mem_span_singleton_self v₁))
    have hline_top : line₁ = ⊤ := (hV_H line₁ fun g w hw ↦ htop_le (Subgroup.mem_top g) w
      hw).resolve_left hline_ne_bot
    have hfin_line_eq : Module.finrank K line₁ = 3 := by rw [hline_top, finrank_top, hfinV]
    have hfin_line_1 : Module.finrank K line₁ = 1 := finrank_span_singleton hv₁_ne
    omega
  exact (isAbsIrreducible_iff_groupMatrixSpan_eq_top _).mpr (groupMatrixSpan_eq_top_of_algClosure
    fun W hW ↦ hV_H₀ W fun h₀ v hv ↦ hW _ (Subgroup.mem_map_of_mem H.subtype h₀.2) v hv)
/-- **Guralnick--Herzig--Taylor--Thorne Proposition A.6** in dimension $3$ for $l \ge 7$. -/
theorem semisimpleSpan_eq_top_of_propA6 {k : Type u} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime
    l)] (hl : 7 ≤ l) {H : Subgroup (GL (Fin 3) k)} [Finite H] (hIrr : IsAbsIrreducible H) (hcard :
    ¬ l ∣ Nat.card (semisimpleSubgroup l H)) : semisimpleSpan k l H = ⊤ ∧ Module.finrank k
    (semisimpleSpan k l H) = 9 := by
  have hH₀_span := (isAbsIrreducible_semisimpleSubgroup hl hIrr).2
  have hle : groupMatrixSpan k ((semisimpleSubgroup l H).map H.subtype) ≤ semisimpleSpan k l H := by
    refine Submodule.span_le.mpr fun _ ⟨g, hg, hval⟩ ↦ ?_
    rcases Subgroup.mem_map.mp hg with ⟨h, hh₀, rfl⟩
    let h_sub : semisimpleSubgroup l H := ⟨h, hh₀⟩
    have hss : IsPrimeToCharOrder l h_sub :=
      ⟨orderOf_pos h_sub, fun hdvd ↦ hcard (dvd_trans hdvd (orderOf_dvd_natCard h_sub))⟩
    exact subset_span ⟨h.1, h.2, isPrimeToCharOrder_coe_iff.mpr
      (isPrimeToCharOrder_coe_iff.mpr hss), hval⟩
  have htop : semisimpleSpan k l H = ⊤ := top_unique (hH₀_span ▸ hle)
  exact ⟨htop, by rw [htop, finrank_top, finrank_matrix_fin_three]⟩
end VandermondeAndPropA6

/-! ### 3. Weak Adequacy, Trace Separation, and Thorne Lemma 2.3 Subgroup Persistence -/

section WeakAdequacyAndPersistence
/-- Nondegenerate trace-separation (weak adequacy) predicate at `l`. -/
def IsTraceSeparating {k : Type*} [CommRing k] (l : ℕ) (H : Subgroup (GL (Fin 3) k)) : Prop := ∀ X :
    Matrix (Fin 3) (Fin 3) k, X ≠ 0 → ∃ h ∈ H, IsPrimeToCharOrder l h ∧ trace (h.val * X) ≠ 0
/-- Equivalence unfolding of `IsTraceSeparating`. -/
@[scoped simp] theorem isTraceSeparating_iff {k : Type*} [CommRing k] {l : ℕ} {H : Subgroup (GL (Fin
    3) k)} : IsTraceSeparating l H ↔ ∀ X : Matrix (Fin 3) (Fin 3) k, X ≠ 0 → ∃ h ∈ H,
    IsPrimeToCharOrder l h ∧ trace (h.val * X) ≠ 0 := Iff.rfl
/-- Equivalence `semisimpleSpan k l H = ⊤ ↔ IsTraceSeparating l H` over any field `k`. -/
theorem semisimpleSpan_eq_top_iff_isTraceSeparating {k : Type*} [Field k] (l : ℕ) (H : Subgroup (GL
    (Fin 3) k)) : semisimpleSpan k l H = ⊤ ↔ IsTraceSeparating l H := by
  rw [submodule_eq_top_iff_trace]
  refine ⟨fun hsep X hX ↦ ?_, fun hsep X hX ↦ ?_⟩
  · by_contra hnone
    push Not at hnone
    obtain ⟨M, hM, htr_ne⟩ := hsep X hX
    have htr0 : ∀ N ∈ semisimpleSpan k l H, trace (N * X) = 0 := fun N hN ↦ by
      induction hN using Submodule.span_induction with
      | mem A hA =>
        rcases hA with ⟨h, hh, hss, rfl⟩
        exact hnone h hh hss
      | zero => rw [zero_mul, Matrix.trace_zero]
      | add A B _ _ ihA ihB => rw [add_mul, Matrix.trace_add, ihA, ihB, add_zero]
      | smul c A _ ihA => rw [Matrix.smul_mul, Matrix.trace_smul, ihA, smul_zero]
    exact htr_ne (htr0 M hM)
  · obtain ⟨h, hh, hss, htr⟩ := hsep X hX
    exact ⟨h.val, subset_span ⟨h, hh, hss, rfl⟩, htr⟩
/-- Positive producer for `IsTraceSeparating` under GHTT Proposition A.6. -/
theorem isTraceSeparating_of_propA6 {k : Type u} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime l)]
    (hl : 7 ≤ l) {H : Subgroup (GL (Fin 3) k)} [Finite H] (hIrr : IsAbsIrreducible H) (hcard : ¬ l
    ∣ Nat.card (semisimpleSubgroup l H)) : IsTraceSeparating l H :=
    (semisimpleSpan_eq_top_iff_isTraceSeparating l H).mp (semisimpleSpan_eq_top_of_propA6 hl hIrr
    hcard).1
/-- Trace pairing against a rank-$1$ outer product `vecMulVec v φ`. -/
@[scoped simp] theorem trace_mul_vecMulVec {k : Type*} [CommRing k] (A : Matrix (Fin 3) (Fin 3) k)
    (v φ : Fin 3 → k) : trace (A * vecMulVec v φ) = φ ⬝ᵥ A.mulVec v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Rank-$1$ projector separation and linear functional surjectivity on `semisimpleSpan k l H`. -/
theorem rank_one_separation_and_functional_surj {k : Type*} [Field k] {l : ℕ} {H : Subgroup (GL (Fin
    3) k)} (htop : semisimpleSpan k l H = ⊤) : (∀ v φ : Fin 3 → k, vecMulVec v φ ≠ 0 → ∃ h ∈ H,
    IsPrimeToCharOrder l h ∧ φ ⬝ᵥ h.val.mulVec v ≠ 0) ∧ (∀ (f : Matrix (Fin 3) (Fin 3) k →ₗ[k] k), f
    ≠ 0 → ∀ c : k, ∃ M ∈ semisimpleSpan k l H, f M = c) := by
  have hsep := (semisimpleSpan_eq_top_iff_isTraceSeparating l H).mp htop
  refine ⟨fun v φ hne ↦ ?_, fun f hf c ↦ ?_⟩
  · obtain ⟨h, hh, hss, htr⟩ := hsep (vecMulVec v φ) hne
    exact ⟨h, hh, hss, by rwa [trace_mul_vecMulVec] at htr⟩
  · obtain ⟨A, hA⟩ : ∃ A, f A ≠ 0 := by
      by_contra hall
      exact hf (LinearMap.ext fun A ↦ not_ne_iff.mp fun h ↦ hall ⟨A, h⟩)
    exact ⟨(c * (f A)⁻¹) • A, htop ▸ Submodule.mem_top, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hA, mul_one]⟩
/-- Every element of prime-to-`l` order lies in the kernel of any homomorphism into an `l`-group. -/
theorem apply_eq_one_of_isPGroup {l : ℕ} [Fact (Nat.Prime l)] {G Γ : Type*} [Group G] [Group Γ] (hΓ
    : IsPGroup l Γ) (χ : G →* Γ) {g : G} (hg : IsPrimeToCharOrder l g) : χ g = 1 := by
  obtain ⟨r, hr⟩ := hΓ (χ g)
  have hcop : Nat.Coprime (l ^ r) (orderOf g) := ((Fact.out : Nat.Prime l).coprime_iff_not_dvd.mpr
    hg.2).pow_left r
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hr)
    (orderOf_map_dvd χ g))
private theorem semisimpleSpan_eq_of_forall_mem {k : Type*} [CommRing k] (l : ℕ) {H H' : Subgroup
    (GL (Fin 3) k)} (hle : H' ≤ H) (hall : ∀ h ∈ H, IsPrimeToCharOrder l h → h ∈ H') :
    semisimpleMatrices l H' = semisimpleMatrices l H ∧ semisimpleSpan k l H' = semisimpleSpan k l H
    := by
  have hmat : semisimpleMatrices l H' = semisimpleMatrices l H := Set.Subset.antisymm
    (semisimpleSpan_mono k l hle).1 fun _ ⟨h, hh, hss, hval⟩ ↦ ⟨h, hall h hh hss, hss, hval⟩
  exact ⟨hmat, by rw [semisimpleSpan, semisimpleSpan, hmat]⟩
/-- **Thorne Lemma 2.3 (subgroup `l`-group kernel form)**. -/
theorem semisimpleSpan_ker_eq (k : Type*) [CommRing k] {l : ℕ} [Fact (Nat.Prime l)] {H : Subgroup
    (GL (Fin 3) k)} {Γ : Type*} [Group Γ] (hΓ : IsPGroup l Γ) (χ : H →* Γ) : semisimpleMatrices l
    (χ.ker.map H.subtype) = semisimpleMatrices l H ∧ semisimpleSpan k l (χ.ker.map H.subtype) =
    semisimpleSpan k l H := by
  refine semisimpleSpan_eq_of_forall_mem l (Subgroup.map_subtype_le χ.ker) fun h hh hss ↦ ?_
  have hss_sub : IsPrimeToCharOrder l (⟨h, hh⟩ : H) :=
    (isPrimeToCharOrder_coe_iff (h := (⟨h, hh⟩ : H))).mp hss
  exact Subgroup.mem_map_of_mem H.subtype (MonoidHom.mem_ker.mpr (apply_eq_one_of_isPGroup hΓ χ
    hss_sub))
/-- **Thorne Lemma 2.3 (normal `l`-power index subgroup form)**. -/
theorem semisimpleSpan_eq_of_relIndex_pow (k : Type*) [CommRing k] {l r : ℕ} [Fact (Nat.Prime l)] {H
    H' : Subgroup (GL (Fin 3) k)} (hle : H' ≤ H) [hnorm : (H'.subgroupOf H).Normal] (hidx :
    H'.relIndex H = l ^ r) : semisimpleMatrices l H' = semisimpleMatrices l H ∧ semisimpleSpan k l
    H' = semisimpleSpan k l H := by
  have hpQ : IsPGroup l (H ⧸ H'.subgroupOf H) := IsPGroup.of_card hidx
  let χ : H →* H ⧸ H'.subgroupOf H := QuotientGroup.mk' (H'.subgroupOf H)
  have hker_eq : χ.ker.map H.subtype = H' := by
    rw [QuotientGroup.ker_mk', Subgroup.subgroupOf_map_subtype, inf_of_le_left hle]
  exact hker_eq ▸ semisimpleSpan_ker_eq k hpQ χ
/-- **Thorne Lemma 2.3 (representation `l`-group kernel restriction)**. -/
theorem semisimpleSpan_range_ker_eq (k : Type*) [CommRing k] {l : ℕ} [Fact (Nat.Prime l)] {G Γ :
    Type*} [Group G] [Finite G] [Group Γ] (hΓ : IsPGroup l Γ) (ρ : G →* GL (Fin 3) k) (χ : G →* Γ) :
    semisimpleMatrices l (ρ.comp χ.ker.subtype).range = semisimpleMatrices l ρ.range ∧
    semisimpleSpan k l (ρ.comp χ.ker.subtype).range = semisimpleSpan k l ρ.range := by
  have hle : (ρ.comp χ.ker.subtype).range ≤ ρ.range := fun _ ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
  refine semisimpleSpan_eq_of_forall_mem l hle ?_
  rintro h ⟨g, rfl⟩ hss
  have hpos_g : 0 < orderOf g := orderOf_pos g
  let e := (orderOf g).factorization l
  let m := ordCompl[l] (orderOf g)
  have hcop_l : Nat.Coprime l m := Nat.coprime_ordCompl Fact.out hpos_g.ne'
  have hord_g : orderOf g = l ^ e * m := (Nat.ordProj_mul_ordCompl_eq_self (orderOf g) l).symm
  have hext := jordan_power_extraction (⊤ : Subgroup G) (Subgroup.mem_top g) (Nat.ordCompl_pos l
    hpos_g.ne') hcop_l hord_g
  let b := coprimeFactor l e m (hcop_l.pow_left e)
  have hg'_ker : g ^ (l ^ e * b) ∈ χ.ker := MonoidHom.mem_ker.mpr (apply_eq_one_of_isPGroup hΓ χ
    hext.2.2.1)
  have hdvd_m : orderOf (ρ g) ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd (orderOf_map_dvd ρ g) hss.2
  have hmod_m : (l ^ e * b) % orderOf (ρ g) = 1 % orderOf (ρ g) := Nat.ModEq.of_dvd hdvd_m
    (mul_coprimeFactor_modEq_one (hcop_l.pow_left e))
  refine ⟨⟨g ^ (l ^ e * b), hg'_ker⟩, ?_⟩
  change ρ (g ^ (l ^ e * b)) = ρ g
  rw [map_pow, ← pow_mod_orderOf (ρ g) (l ^ e * b), hmod_m, pow_mod_orderOf, pow_one]
/-- Persistence of `semisimpleSpan k l H' = ⊤` on finite subgroups avoiding collapse at `7 ≤ l`. -/
theorem semisimpleSpan_persist_of_absIrreducible {k : Type u} [Field k] {l : ℕ} [CharP k l] [Fact
    (Nat.Prime l)] (hl : 7 ≤ l) {H H' : Subgroup (GL (Fin 3) k)} [Finite H'] (hle : H' ≤ H) (hIrr :
    IsAbsIrreducible H') (hcard : ¬ l ∣ Nat.card (semisimpleSubgroup l H')) : H' ≤ H ∧
    semisimpleSpan k l H' = ⊤ ∧ IsTraceSeparating l H' := ⟨hle, (semisimpleSpan_eq_top_of_propA6 hl
    hIrr hcard).1, isTraceSeparating_of_propA6 hl hIrr hcard⟩
end WeakAdequacyAndPersistence

/-! ### 4. Closed Ground Realizations Over `ZMod 7` and `ZMod 11` and Kernel Persistence -/

section GroundRealizations
/-- Regular semisimple diagonal matrix $\mathrm{diag}(1, 2, 4)$ over $\mathbb{Z}/7\mathbb{Z}$. -/
def diagMod7 : GL (Fin 3) (ZMod 7) :=
  ⟨diagonal ![1, 2, 4], diagonal ![1, 4, 2], by decide, by decide⟩
/-- `diagMod7` has exact multiplicative order `3`, hence prime-to-$7$ order. -/
theorem orderOf_diagMod7 : orderOf diagMod7 = 3 ∧ IsPrimeToCharOrder 7 diagMod7 := by
  have hord : orderOf diagMod7 = 3 := @orderOf_eq_prime _ _ diagMod7 3 ⟨by decide⟩ (by decide) (by
    decide)
  refine ⟨hord, ?_⟩
  rw [isPrimeToCharOrder_iff, hord]
  exact ⟨Nat.zero_lt_succ 2, fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)⟩
/-- Ground subgroup $H_7 = \langle \mathrm{diag}(1, 2, 4), P_3 \rangle$ over `ZMod 7`. -/
def monomialMod7 : Subgroup (GL (Fin 3) (ZMod 7)) := Subgroup.closure {diagMod7, cyclePerm (ZMod 7)}
private theorem distinct_diagMod7 :
    ∀ a b : Fin 3, a ≠ b →
      (![1, 2, 4] : Fin 3 → ZMod 7) a - (![1, 2, 4] : Fin 3 → ZMod 7) b ≠ 0 := by decide
/-- Ground 1 (`ZMod 7`) full semisimple span and `finrank = 9`. -/
theorem semisimpleSpan_monomialMod7 : semisimpleSpan (ZMod 7) 7 monomialMod7 = ⊤ ∧ Module.finrank
    (ZMod 7) (semisimpleSpan (ZMod 7) 7 monomialMod7) = 9 := by
  have h7ne3 : (7 : ℕ) ≠ 3 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact semisimpleSpan_eq_top_of_monomial h7ne3 (subset_closure (Set.mem_insert _ _))
    orderOf_diagMod7.2 rfl distinct_diagMod7 (subset_closure (Set.mem_insert_of_mem _
    (Set.mem_singleton _)))
/-- Ground 1 (`ZMod 7`) absolute irreducibility and trace separation of `monomialMod7`. -/
theorem isAbsIrreducible_monomialMod7 : IsAbsIrreducible monomialMod7 ∧ IsTraceSeparating 7
    monomialMod7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have htop := semisimpleSpan_monomialMod7.1
  have hle := semisimpleSpan_le_groupMatrixSpan (ZMod 7) 7 monomialMod7
  rw [htop, top_le_iff] at hle
  exact ⟨(isAbsIrreducible_iff_groupMatrixSpan_eq_top _).mpr hle,
    (semisimpleSpan_eq_top_iff_isTraceSeparating 7 monomialMod7).mp htop⟩
/-- Regular semisimple diagonal matrix $\mathrm{diag}(1, 3, 9)$ over $\mathbb{Z}/11\mathbb{Z}$. -/
def diagMod11 : GL (Fin 3) (ZMod 11) :=
  ⟨diagonal ![1, 3, 9], diagonal ![1, 4, 5], by decide, by decide⟩
/-- `diagMod11` has exact multiplicative order `5`, hence prime-to-$11$ order. -/
theorem orderOf_diagMod11 : orderOf diagMod11 = 5 ∧ IsPrimeToCharOrder 11 diagMod11 := by
  have hord : orderOf diagMod11 = 5 := @orderOf_eq_prime _ _ diagMod11 5 ⟨by decide⟩ (by decide) (by
    decide)
  refine ⟨hord, ?_⟩
  rw [isPrimeToCharOrder_iff, hord]
  exact ⟨Nat.zero_lt_succ 4, fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)⟩
/-- Ground subgroup $H_{11} = \langle \mathrm{diag}(1, 3, 9), P_3 \rangle$ over `ZMod 11`. -/
def monomialMod11 : Subgroup (GL (Fin 3) (ZMod 11)) := Subgroup.closure {diagMod11, cyclePerm (ZMod
    11)}
private theorem distinct_diagMod11 :
    ∀ a b : Fin 3, a ≠ b →
      (![1, 3, 9] : Fin 3 → ZMod 11) a - (![1, 3, 9] : Fin 3 → ZMod 11) b ≠ 0 := by decide
/-- Ground 2 (`ZMod 11`) full semisimple span and `finrank = 9`. -/
theorem semisimpleSpan_monomialMod11 : semisimpleSpan (ZMod 11) 11 monomialMod11 = ⊤ ∧
    Module.finrank (ZMod 11) (semisimpleSpan (ZMod 11) 11 monomialMod11) = 9 := by
  have h11ne3 : (11 : ℕ) ≠ 3 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact semisimpleSpan_eq_top_of_monomial h11ne3 (subset_closure (Set.mem_insert _ _))
    orderOf_diagMod11.2 rfl distinct_diagMod11 (subset_closure (Set.mem_insert_of_mem _
    (Set.mem_singleton _)))
/-- Ground 2 (`ZMod 11`) absolute irreducibility and trace separation of `monomialMod11`. -/
theorem isAbsIrreducible_monomialMod11 : IsAbsIrreducible monomialMod11 ∧ IsTraceSeparating 11
    monomialMod11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have htop := semisimpleSpan_monomialMod11.1
  have hle := semisimpleSpan_le_groupMatrixSpan (ZMod 11) 11 monomialMod11
  rw [htop, top_le_iff] at hle
  exact ⟨(isAbsIrreducible_iff_groupMatrixSpan_eq_top _).mpr hle,
    (semisimpleSpan_eq_top_iff_isTraceSeparating 11 monomialMod11).mp htop⟩
/-- First-factor representation of $H_7 \times \mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$. -/
def prodRepMod7 : monomialMod7 × Multiplicative (ZMod 7) →* GL (Fin 3) (ZMod 7) :=
    monomialMod7.subtype.comp (MonoidHom.fst monomialMod7 (Multiplicative (ZMod 7)))
/-- Surjective $7$-group character onto $\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$. -/
def sevenCharMod7 : monomialMod7 × Multiplicative (ZMod 7) →* Multiplicative (ZMod 7) :=
    MonoidHom.snd monomialMod7 (Multiplicative (ZMod 7))
/-- Explicit persistence on the strict index-$7$ normal kernel `sevenCharMod7.ker`. -/
theorem semisimpleSpan_ker_sevenCharMod7 : (MonoidHom.ker sevenCharMod7).index = 7 ∧ semisimpleSpan
    (ZMod 7) 7 (MonoidHom.comp prodRepMod7 (MonoidHom.ker sevenCharMod7).subtype).range = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsurj : Function.Surjective sevenCharMod7 := fun z ↦ ⟨(1, z), rfl⟩
  have hidx : sevenCharMod7.ker.index = 7 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Nat.card_congr
      Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    rfl
  have hp7 : IsPGroup 7 (Multiplicative (ZMod 7)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_eq_fintype_card, pow_one]
    rfl
  have hrange : prodRepMod7.range = monomialMod7 := le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2) fun g
    hg ↦ ⟨(⟨g, hg⟩, 1), rfl⟩
  have hpers := (semisimpleSpan_range_ker_eq (ZMod 7) hp7 prodRepMod7 sevenCharMod7).2
  rw [hrange, semisimpleSpan_monomialMod7.1] at hpers
  exact ⟨hidx, hpers⟩
end GroundRealizations

/-! ### 5. Sharpness Counterexamples: Unipotent, Reducible, and Index-3 Diagonal Collapse -/

section SharpnessCounterexamples
/-- Unipotent transvection generator $I_3 + E_{0, 1} \in \mathrm{GL}_3(\mathbb{Z}/7\mathbb{Z})$. -/
def unipGenMod7 : GL (Fin 3) (ZMod 7) :=
  ⟨1 + single 0 1 1, 1 - single 0 1 1, by decide, by decide⟩
/-- `unipGenMod7` has exact order `7`. -/
theorem orderOf_unipGenMod7 : orderOf unipGenMod7 = 7 := @orderOf_eq_prime _ _ unipGenMod7 7 ⟨by
    decide⟩ (by decide) (by decide)
/-- Cyclic unipotent subgroup $U_7 = \langle I_3 + E_{0, 1} \rangle$ over `ZMod 7`. -/
def unipMod7 : Subgroup (GL (Fin 3) (ZMod 7)) := Subgroup.zpowers unipGenMod7
/-- **Sharpness I (unipotent $7$-group collapse)** on `unipMod7`. -/
theorem sharpness_unipMod7 : semisimpleMatrices 7 unipMod7 = {1} ∧ semisimpleSpan (ZMod 7) 7
    unipMod7 ≠ ⊤ ∧ Module.finrank (ZMod 7) (semisimpleSpan (ZMod 7) 7 unipMod7) = 1 := by
  have hpow7 : unipGenMod7 ^ 7 = 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmat : semisimpleMatrices 7 unipMod7 = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_semisimpleSpan (ZMod 7) 7
      _).1)
    rintro A ⟨h, hh, hss, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hh with ⟨z, rfl⟩
    have hz7 : (unipGenMod7 ^ z) ^ 7 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm z _, zpow_mul, zpow_natCast, hpow7, one_zpow]
    have hdvd7 : orderOf (unipGenMod7 ^ z) ∣ 7 := orderOf_dvd_of_pow_eq_one hz7
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime 7)).mp hdvd7 with h1 | h7
    · rw [orderOf_eq_one_iff.mp h1, Units.val_one]
      exact Set.mem_singleton _
    · exact False.elim (hss.2 ⟨1, by omega⟩)
  have hrank : Module.finrank (ZMod 7) (semisimpleSpan (ZMod 7) 7 unipMod7) = 1 := by
    rw [semisimpleSpan, hmat, finrank_span_singleton (one_ne_zero : (1 : Matrix _ _ _) ≠ 0)]
  refine ⟨hmat, fun htop ↦ ?_, hrank⟩
  have hr9 : Module.finrank (ZMod 7) (semisimpleSpan (ZMod 7) 7 unipMod7) = 9 := by
    rw [htop, finrank_top, finrank_matrix_fin_three]
  omega
/-- **Sharpness II (universal reducible $e_0$-line collapse)**. -/
theorem sharpness_reducible_fixes_e0 {k : Type*} [Field k] (l : ℕ) {H : Subgroup (GL (Fin 3) k)}
    (hfix : ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 2 0 = 0) : (∀ M ∈ semisimpleSpan k l H, M 1 0 = 0) ∧
    semisimpleSpan k l H ≠ ⊤ ∧ (∀ h ∈ H, trace (h.val * single 0 1 1) = 0) ∧ ¬ IsTraceSeparating l H
    := by
  have hentry : ∀ M ∈ semisimpleSpan k l H, M 1 0 = 0 := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem A hA =>
      rcases hA with ⟨h, hh, _, rfl⟩
      exact (hfix h hh).1
    | zero => rfl
    | add A B _ _ ihA ihB => simp [ihA, ihB]
    | smul c A _ ihA => simp [ihA]
  have hne_top : semisimpleSpan k l H ≠ ⊤ := fun htop ↦
    one_ne_zero (α := k) (by simpa using hentry (single 1 0 (1 : k)) (htop ▸ Submodule.mem_top))
  have htr0 : ∀ h ∈ H, trace (h.val * single 0 1 1) = 0 := fun h hh ↦ by
    rw [Matrix.trace_mul_comm, trace_single_mul, one_mul, (hfix h hh).1]
  exact ⟨hentry, hne_top, htr0, fun hsep ↦ hne_top ((semisimpleSpan_eq_top_iff_isTraceSeparating l
    H).mpr hsep)⟩
/-- Coordinate-swapping reflection fixing $e_0$ over `ZMod 7`. -/
def swap12Mod7 : GL (Fin 3) (ZMod 7) := ⟨Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
   Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], by decide, by decide⟩
/-- Concrete non-abelian reducible $7'$-subgroup fixing $e_0$ over `ZMod 7`. -/
def redMod7 : Subgroup (GL (Fin 3) (ZMod 7)) := Subgroup.closure {diagMod7, swap12Mod7}
/-- `swap12Mod7` has order `2`, and both generators belong to `redMod7`. -/
theorem mem_and_orderOf_redMod7 : orderOf swap12Mod7 = 2 ∧ diagMod7 ∈ redMod7 ∧ swap12Mod7 ∈ redMod7
    := ⟨@orderOf_eq_prime _ _ swap12Mod7 2 ⟨by decide⟩ (by decide) (by decide), subset_closure
    (Set.mem_insert _ _), subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
/-- Ground instantiation of Sharpness II on `redMod7`. -/
theorem sharpness_redMod7 : semisimpleSpan (ZMod 7) 7 redMod7 ≠ ⊤ ∧ ¬ IsTraceSeparating 7 redMod7 ∧
    (∀ h ∈ redMod7, trace (h.val * single 0 1 1) = 0) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmul {a b : GL (Fin 3) (ZMod 7)} (hb : b.val 1 0 = 0 ∧ b.val 2 0 = 0) (r : Fin 3)
      (hr : a.val r 0 = 0) : (a * b).val r 0 = 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hr, hb.1, hb.2]
    ring
  let fixSub := subgrpOfMulClosed {g : GL (Fin 3) (ZMod 7) | g.val 1 0 = 0 ∧ g.val 2 0 = 0}
    ⟨rfl, rfl⟩ fun ha hb ↦ ⟨hmul hb 1 ha.1, hmul hb 2 ha.2⟩
  have hle : redMod7 ≤ fixSub := (Subgroup.closure_le _).mpr <| by
    rintro g (rfl | rfl)
    all_goals exact ⟨rfl, rfl⟩
  have hsharp := sharpness_reducible_fixes_e0 7 fun h hh ↦ hle hh
  exact ⟨hsharp.2.1, hsharp.2.2.2, hsharp.2.2.1⟩
/-- Index-$3$ normal diagonal subgroup inside `monomialMod7`. -/
def diagSubMod7 : Subgroup (GL (Fin 3) (ZMod 7)) := Subgroup.closure {diagMod7, cyclePerm (ZMod 7) *
    diagMod7 * (cyclePerm (ZMod 7))⁻¹}
private theorem diagSubMod7_le_and_isDiag : diagSubMod7 ≤ monomialMod7 ∧ ∀ g ∈ diagSubMod7,
    g.val.IsDiag := by
  have hval_conj : (cyclePerm (ZMod 7) * diagMod7 * (cyclePerm (ZMod 7))⁻¹).val =
      diagonal ![4, 1, 2] := by decide
  have hd : diagMod7 ∈ monomialMod7 := subset_closure (Set.mem_insert _ _)
  have hp : cyclePerm (ZMod 7) ∈ monomialMod7 := subset_closure (Set.mem_insert_of_mem _
    (Set.mem_singleton _))
  have hle : diagSubMod7 ≤ monomialMod7 := (Subgroup.closure_le _).mpr <| by
    rintro g (rfl | rfl)
    · exact hd
    · exact monomialMod7.mul_mem (monomialMod7.mul_mem hp hd) (monomialMod7.inv_mem hp)
  let dHom := Units.map (Matrix.diagonalRingHom (Fin 3) (ZMod 7)).toMonoidHom
  have hrange : diagSubMod7 ≤ dHom.range := (Subgroup.closure_le _).mpr <| by
    rintro g (rfl | rfl)
    · exact ⟨⟨![1, 2, 4], ![1, 4, 2], by decide, by decide⟩, rfl⟩
    · exact ⟨⟨![4, 1, 2], ![2, 1, 4], by decide, by decide⟩, Units.ext hval_conj.symm⟩
  refine ⟨hle, fun g hg ↦ ?_⟩
  rcases hrange hg with ⟨u, rfl⟩
  exact Matrix.isDiag_diagonal u.val
/-- Normality and exact relative index `3` of `diagSubMod7` inside `monomialMod7`. -/
theorem diagSubMod7_normal_and_relIndex : (Subgroup.subgroupOf diagSubMod7 monomialMod7).Normal ∧
    Subgroup.relIndex diagSubMod7 monomialMod7 = 3 := by
  have hconj_raw : cyclePerm (ZMod 7) * (cyclePerm (ZMod 7) * diagMod7 * (cyclePerm (ZMod 7))⁻¹) *
      (cyclePerm (ZMod 7))⁻¹ = (diagMod7 * (cyclePerm (ZMod 7) * diagMod7 *
      (cyclePerm (ZMod 7))⁻¹))⁻¹ := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let p := cyclePerm (ZMod 7)
  have hg₀_mem : diagMod7 ∈ diagSubMod7 := subset_closure (Set.mem_insert _ _)
  have hg₁_mem : p * diagMod7 * p⁻¹ ∈ diagSubMod7 := subset_closure (Set.mem_insert_of_mem _
    (Set.mem_singleton _))
  have hnorm_p : ∀ d ∈ diagSubMod7, p * d * p⁻¹ ∈ diagSubMod7 := fun d hd ↦
    ((Subgroup.closure_le _).mpr (by
      rintro x (rfl | rfl)
      · exact hg₁_mem
      · change p * (p * diagMod7 * p⁻¹) * p⁻¹ ∈ diagSubMod7
        rw [hconj_raw]
        exact diagSubMod7.inv_mem (diagSubMod7.mul_mem hg₀_mem hg₁_mem)) :
      diagSubMod7 ≤ diagSubMod7.comap (MulAut.conj p).toMonoidHom) hd
  have hnorm_pow : ∀ (n : ℕ), ∀ d ∈ diagSubMod7, p ^ n * d * (p ^ n)⁻¹ ∈ diagSubMod7 := fun n ↦
    Nat.rec (fun d hd ↦ by simpa using hd)
      (fun _ ih d hd ↦ by simpa [pow_succ, mul_assoc] using ih _ (hnorm_p d hd)) n
  have hp_mod : ∀ k : ℕ, p ^ k = p ^ (k % 3) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, cyclePerm_pow_three, one_pow, one_mul]
  let cosetSub := subgrpOfMulClosed
    {x : GL (Fin 3) (ZMod 7) | ∃ s : Fin 3, ∃ d ∈ diagSubMod7, x = p ^ s.val * d}
    ⟨0, 1, diagSubMod7.one_mem, by simp⟩
    fun {x y} ⟨s₁, d₁, hd₁, hx⟩ ⟨s₂, d₂, hd₂, hy⟩ ↦ by
      subst hx hy
      refine ⟨s₁ + s₂, (p ^ (3 - s₂.val) * d₁ * (p ^ (3 - s₂.val))⁻¹) * d₂, diagSubMod7.mul_mem
        (hnorm_pow (3 - s₂.val) d₁ hd₁) hd₂, ?_⟩
      have hp3 : p ^ s₂.val * p ^ (3 - s₂.val) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt s₂.isLt), cyclePerm_pow_three]
      rw [Fin.val_add, ← hp_mod (s₁.val + s₂.val), pow_add,
        eq_comm.mp (inv_eq_of_mul_eq_one_left hp3)]
      group
  have hmono_le : monomialMod7 ≤ cosetSub := (Subgroup.closure_le _).mpr <| by
    rintro x (rfl | rfl)
    · exact ⟨0, diagMod7, hg₀_mem, by simp⟩
    · exact ⟨1, 1, diagSubMod7.one_mem, by simp [p]⟩
  have hNormal : (Subgroup.subgroupOf diagSubMod7 monomialMod7).Normal :=
    ⟨fun n hn g ↦ Subgroup.mem_subgroupOf.mpr <| by
      rcases hmono_le g.2 with ⟨s, d, hd, hg_eq⟩
      change g.1 * n.1 * g.1⁻¹ ∈ diagSubMod7
      rw [hg_eq, show (p ^ s.val * d) * n.1 * (p ^ s.val * d)⁻¹ =
        p ^ s.val * (d * n.1 * d⁻¹) * (p ^ s.val)⁻¹ by group]
      exact hnorm_pow s.val _ (diagSubMod7.mul_mem (diagSubMod7.mul_mem hd hn)
        (diagSubMod7.inv_mem hd))⟩
  have : (Subgroup.subgroupOf diagSubMod7 monomialMod7).Normal := hNormal
  let pH : monomialMod7 := ⟨p, subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let qMap : Fin 3 → monomialMod7 ⧸ Subgroup.subgroupOf diagSubMod7 monomialMod7 := fun s ↦
    QuotientGroup.mk (pH ^ s.val)
  have hq_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    rcases hmono_le m.2 with ⟨s, d, hd, hm_eq⟩
    refine ⟨s, QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)⟩
    change ((pH ^ s.val)⁻¹ * m : monomialMod7).1 ∈ diagSubMod7
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, hm_eq]
    rwa [show (p ^ s.val)⁻¹ * (p ^ s.val * d) = d by group]
  have hq_inj : Function.Injective qMap := fun s₁ s₂ hs ↦ by
    by_contra hne
    have hdiag := diagSubMod7_le_and_isDiag.2 _
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hs))
    let diff : Fin 3 := s₂ - s₁
    have hp_eq : ((pH ^ s₁.val)⁻¹ * pH ^ s₂.val : monomialMod7).1 = p ^ diff.val := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subgroup.coe_pow]
      apply mul_left_cancel (a := p ^ s₁.val)
      rw [← mul_assoc, mul_inv_cancel, one_mul, ← pow_add, hp_mod (s₁.val + diff.val), (Fin.val_add
        s₁ diff).symm, add_sub_cancel]
    have h0 : (p ^ diff.val).val diff 0 = 0 := (hp_eq ▸ hdiag) (sub_ne_zero.mpr (Ne.symm hne))
    rw [cyclePerm_pow_apply diff.val diff 0,
      show diff.val • (1 : Fin 3) = diff from match diff with | 0 => rfl | 1 => rfl | 2 => rfl,
      zero_add] at h0
    simp at h0
  exact ⟨hNormal, by
    change Nat.card (monomialMod7 ⧸ Subgroup.subgroupOf diagSubMod7 monomialMod7) = 3
    rw [← Nat.card_congr (Equiv.ofBijective qMap ⟨hq_inj, hq_surj⟩), Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩
/-- **Sharpness III (index-$3$ non-$\ell$-power normal subgroup collapse in Thorne Lemma 2.3)**. -/
theorem sharpness_diagSubMod7 : single 0 1 (1 : ZMod 7) ∉ semisimpleSpan (ZMod 7) 7 diagSubMod7 ∧
    semisimpleSpan (ZMod 7) 7 diagSubMod7 ≠ ⊤ ∧ Module.finrank (ZMod 7) (semisimpleSpan (ZMod 7) 7
    diagSubMod7) = 3 ∧ ¬ IsTraceSeparating 7 diagSubMod7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let diagMod : Submodule (ZMod 7) (Matrix (Fin 3) (Fin 3) (ZMod 7)) :=
    { carrier := {M | M.IsDiag}, zero_mem' := fun _ _ _ ↦ rfl,
      add_mem' := fun hA hB _ _ hij ↦ by simp [hA hij, hB hij],
      smul_mem' := fun c _ hA _ _ hij ↦ by simp [hA hij] }
  have hle : semisimpleSpan (ZMod 7) 7 diagSubMod7 ≤ diagMod :=
    Submodule.span_le.mpr fun _ ⟨h, hh, _, hval⟩ _ _ hrc ↦
      hval ▸ diagSubMod7_le_and_isDiag.2 h hh hrc
  have hnot_mem : single 0 1 (1 : ZMod 7) ∉ semisimpleSpan (ZMod 7) 7 diagSubMod7 := fun hmem ↦ by
    have h01 : single (0 : Fin 3) 1 (1 : ZMod 7) 0 1 = 0 := (hle hmem) Fin.zero_ne_one
    simp at h01
  have hne_top : semisimpleSpan (ZMod 7) 7 diagSubMod7 ≠ ⊤ := fun htop ↦ hnot_mem (htop ▸
    Submodule.mem_top)
  let toVec : diagMod →ₗ[ZMod 7] (Fin 3 → ZMod 7) :=
    ⟨⟨fun M ↦ Matrix.diag M.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hinj_to : Function.Injective toVec := fun M N hMN ↦ Subtype.ext <| Matrix.ext fun r c ↦ by
    rcases eq_or_ne r c with rfl | hrc
    · exact congr_fun hMN r
    · exact (M.2 hrc).trans (N.2 hrc).symm
  have hrank_le : Module.finrank (ZMod 7) (semisimpleSpan (ZMod 7) 7 diagSubMod7) ≤ 3 := by
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank (ZMod 7) diagMod ≤ Module.finrank (ZMod 7) (Fin 3 → ZMod 7) :=
      (LinearEquiv.ofInjective toVec hinj_to).finrank_eq.trans_le (Submodule.finrank_le _)
    rw [Module.finrank_pi, Fintype.card_fin] at h2
    omega
  have hli : LinearIndependent (ZMod 7) (fun i : Fin 3 ↦ (⟨single i i 1,
    diag_single_mem_semisimpleSpan (subset_closure (Set.mem_insert _ _)) orderOf_diagMod7.2 rfl
    distinct_diagMod7 i⟩ : semisimpleSpan (ZMod 7) 7 diagSubMod7)) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hii := congr_fun (congr_fun (congr_arg Subtype.val hg) i) i
      rw [Submodule.coe_sum, Matrix.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        fun b _ hbi ↦ by simp [hbi]] at hii
      simpa using hii
  exact ⟨hnot_mem, hne_top, le_antisymm hrank_le (by simpa using hli.fintype_card_le_finrank),
    fun hsep ↦ hne_top ((semisimpleSpan_eq_top_iff_isTraceSeparating 7 diagSubMod7).mpr hsep)⟩
end SharpnessCounterexamples

end NumberTheory.GaloisDeformation.SemisimpleGenGl3
