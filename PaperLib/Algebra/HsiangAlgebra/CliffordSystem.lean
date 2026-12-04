module

public import PaperLib.Algebra.HsiangAlgebra.Defs
public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz

import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Symmetric Clifford Systems and the Radon--Hurwitz Criterion

Theory of symmetric Clifford systems relative to real bilinear forms and the complete algebraic
proof of the Radon--Hurwitz bound and existence theorem (`HsiangAlgebra` namespace):

1. **Radon--Hurwitz arithmetic specializations**:
   - `HsiangAlgebra.radonHurwitz_eq_of_two_pow_mul_odd`: $\rho(2^{4a + b} k) = 8a + 2^b$ for
     $b \le 3$ and odd $k$.
   - `HsiangAlgebra.sub_one_le_radonHurwitz_iff`: for $p > 0$, $p - 1 \le \rho(p)$ holds if and
     only if $p \in \{1, 2, 4, 8\}$.
2. **Symmetric Clifford systems and Bott mod-$8$ periodicity**:
   - `HsiangAlgebra.IsSymmetricCliffordSystem`: $B$-self-adjoint operator families satisfying
     $P_i P_j + P_j P_i = 2 \delta_{ij} \mathrm{id}_V$.
   - `HsiangAlgebra.IsSymmetricCliffordSystem.even_finrank`,
     `HsiangAlgebra.symmetricCliffordSystem_card_sub_one_le_radonHurwitz`: division-algebra module
     structures ($\mathbb{C}$, $\mathbb{H}$) and Bott mod-$8$ reduction establishing $2 \mid \dim V$
     (for $q \ge 2$) and $q - 1 \le \rho(p)$ when $\dim V = 2p > 0$ and $q > 0$.
   - `HsiangAlgebra.exists_symmetricCliffordSystem_of_le_radonHurwitz`,
     `HsiangAlgebra.exists_isSymmetricCliffordSystem_iff`: Kronecker matrix construction realizing
     traceless symmetric Clifford systems on $\mathbb{R}^{2p}$ whenever $q - 1 \le \rho(p)$.

## Main declarations

- `HsiangAlgebra.radonHurwitz_eq_of_two_pow_mul_odd`,
  `HsiangAlgebra.sub_one_le_radonHurwitz_iff`
- `HsiangAlgebra.IsSymmetricCliffordSystem`,
  `HsiangAlgebra.isSymmetricCliffordSystem_def`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.selfAdjoint`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.anticomm_eq`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.comp_self`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.apply_apply_self`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.comp_anticomm`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.apply_anticomm`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.isometry`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.trace_eq_zero`,
  `HsiangAlgebra.IsSymmetricCliffordSystem.even_finrank`
- `HsiangAlgebra.symmetricCliffordSystem_card_sub_one_le_radonHurwitz`,
  `HsiangAlgebra.exists_symmetricCliffordSystem_of_le_radonHurwitz`,
  `HsiangAlgebra.exists_isSymmetricCliffordSystem_iff`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Radon--Hurwitz arithmetic specializations -/

section RadonHurwitzArithmetic

/-- Explicit evaluation $\rho(2^{4a + b} k) = 8a + 2^b$ of `TauCeti.radonHurwitz` for $b \le 3$ and
odd $k$. -/
theorem radonHurwitz_eq_of_two_pow_mul_odd {m a b k : ℕ} (hb : b ≤ 3) (hk : Odd k)
    (hm : m = 2 ^ (4 * a + b) * k) :
    TauCeti.radonHurwitz m = 8 * a + 2 ^ b := by
  subst hm
  have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hk
  rw [Nat.mul_comm, TauCeti.radonHurwitz_mul_odd hk_mod, TauCeti.radonHurwitz_two_pow,
    TauCeti.radonHurwitzOfVal_four_mul_add a (by omega)]

/-- For positive $p$, the mutant inequality $p - 1 \le \rho(p)$ holds if and only if
$p \in \{1, 2, 4, 8\}$. -/
theorem sub_one_le_radonHurwitz_iff {p : ℕ} (hp : 0 < p) :
    p - 1 ≤ TauCeti.radonHurwitz p ↔ p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8 := by
  have h16 : ∀ d : ℕ, 1 ≤ d → 8 * d + 3 ≤ 16 ^ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d _ ih =>
      calc 8 * (d + 1) + 3 = (8 * d + 3) + 8 := by ring
        _ ≤ 16 ^ d + 8 := Nat.add_le_add_right ih 8
        _ ≤ 16 ^ (d + 1) := by
          rw [pow_succ]
          have : 1 ≤ 16 ^ d := Nat.one_le_pow d 16 (by decide)
          omega
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hself : TauCeti.radonHurwitz p ≤ p := TauCeti.radonHurwitz_le_self p
    rcases Nat.eq_or_lt_of_le hself with heq | hlt
    · exact (TauCeti.radonHurwitz_eq_self_iff hp.ne').mp heq
    · exfalso
      have heq1 : TauCeti.radonHurwitz p = p - 1 := by omega
      rcases Nat.even_or_odd p with hev | hodd
      · have hge2 : 2 ≤ TauCeti.radonHurwitz p :=
          (TauCeti.two_le_radonHurwitz_iff hp).mpr hev
        set v := padicValNat 2 p with hv_def
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne', ← hv_def,
          TauCeti.radonHurwitzOfVal_def] at heq1 hge2
        have hv_pos : 1 ≤ v := by
          by_contra hv0
          have hvz : v = 0 := by omega
          rw [hvz] at hge2
          norm_num at hge2
        obtain ⟨r, hrp⟩ := hev
        have hmod : v % 4 = 0 := by
          have hlt4 : v % 4 < 4 := Nat.mod_lt v (by decide)
          interval_cases hm : v % 4
          · rfl
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
        obtain ⟨d, hd⟩ : ∃ d, v = 4 * d := ⟨v / 4, by omega⟩
        have hd_pos : 1 ≤ d := by omega
        have hdvd : 2 ^ v ∣ p := by
          rw [hv_def, show padicValNat 2 p = multiplicity 2 p from Nat.padicValNat_def]
          exact pow_multiplicity_dvd 2 p
        have hle_pow : 2 ^ v ≤ p := Nat.le_of_dvd hp hdvd
        have hlt_pow : 8 * d + 3 ≤ 2 ^ v := by
          simpa [hd, pow_mul] using h16 d hd_pos
        have hvdiv : v / 4 = d := by omega
        rw [hvdiv, hmod, pow_zero] at heq1
        omega
      · have hr : TauCeti.radonHurwitz p = 1 :=
          TauCeti.radonHurwitz_of_odd (Nat.odd_iff.mp hodd)
        obtain ⟨r, rfl⟩ := hodd
        omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp

end RadonHurwitzArithmetic

/-! ### 2. Symmetric Clifford systems and Radon--Hurwitz characterization -/

section SymmetricCliffordSystem

section BasicAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A $q$-tuple $P : \mathrm{Fin}\, q \to \mathrm{End}_{\mathbb{R}}(V)$ is a **symmetric Clifford
system** relative to a bilinear form $B$ if each $P_i$ is $B$-self-adjoint and
$P_i P_j + P_j P_i = 2 \delta_{ij} \mathrm{id}_V$ for all $i, j$. -/
def IsSymmetricCliffordSystem {q : ℕ} (B : LinearMap.BilinForm ℝ V)
    (P : Fin q → Module.End ℝ V) : Prop :=
  (∀ (i : Fin q) (x y : V), B (P i x) y = B x (P i y)) ∧
    ∀ i j : Fin q,
      P i ∘ₗ P j + P j ∘ₗ P i = if i = j then (2 : ℝ) • LinearMap.id else 0

/-- Definitional unfolding of `HsiangAlgebra.IsSymmetricCliffordSystem`. -/
theorem isSymmetricCliffordSystem_def {q : ℕ} (B : LinearMap.BilinForm ℝ V)
    (P : Fin q → Module.End ℝ V) :
    IsSymmetricCliffordSystem B P ↔
      (∀ (i : Fin q) (x y : V), B (P i x) y = B x (P i y)) ∧
        ∀ i j : Fin q,
          P i ∘ₗ P j + P j ∘ₗ P i = if i = j then (2 : ℝ) • LinearMap.id else 0 :=
  Iff.rfl

/-- $B$-self-adjointness of each operator in a symmetric Clifford system. -/
theorem IsSymmetricCliffordSystem.selfAdjoint {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P)
    (i : Fin q) (x y : V) : B (P i x) y = B x (P i y) :=
  hP.1 i x y

/-- Defining Clifford anticommutator relation of a symmetric Clifford system. -/
theorem IsSymmetricCliffordSystem.anticomm_eq {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) (i j : Fin q) :
    P i ∘ₗ P j + P j ∘ₗ P i = if i = j then (2 : ℝ) • LinearMap.id else 0 :=
  hP.2 i j

/-- Each operator in a symmetric Clifford system is an involution: $P_i \circ P_i = \mathrm{id}$. -/
theorem IsSymmetricCliffordSystem.comp_self {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) (i : Fin q) :
    P i ∘ₗ P i = LinearMap.id := by
  have h := hP.2 i i
  simp only [↓reduceIte, ← two_smul ℝ (P i ∘ₗ P i)] at h
  exact smul_right_injective (Module.End ℝ V) (two_ne_zero' ℝ) h

/-- Pointwise involution property $P_i (P_i x) = x$ in a symmetric Clifford system. -/
theorem IsSymmetricCliffordSystem.apply_apply_self {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) (i : Fin q) (x : V) :
    P i (P i x) = x :=
  DFunLike.congr_fun (hP.comp_self i) x

/-- Distinct operators in a symmetric Clifford system anticommute under composition. -/
theorem IsSymmetricCliffordSystem.comp_anticomm {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) {i j : Fin q}
    (hij : i ≠ j) : P i ∘ₗ P j = -(P j ∘ₗ P i) := by
  have h := hP.2 i j
  simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Pointwise anticommutation $P_i (P_j x) = - P_j (P_i x)$ for $i \neq j$. -/
theorem IsSymmetricCliffordSystem.apply_anticomm {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) {i j : Fin q}
    (hij : i ≠ j) (x : V) : P i (P j x) = -P j (P i x) :=
  DFunLike.congr_fun (hP.comp_anticomm hij) x

/-- Every operator in a symmetric Clifford system preserves $B$: $B(P_i x, P_i y) = B(x, y)$. -/
theorem IsSymmetricCliffordSystem.isometry {q : ℕ} {B : LinearMap.BilinForm ℝ V}
    {P : Fin q → Module.End ℝ V} (hP : IsSymmetricCliffordSystem B P) (i : Fin q) (x y : V) :
    B (P i x) (P i y) = B x y := by
  rw [hP.selfAdjoint i x (P i y), hP.apply_apply_self]

/-- For $q \ge 2$, every operator in a symmetric Clifford system is traceless. -/
theorem IsSymmetricCliffordSystem.trace_eq_zero {q : ℕ}
    {B : LinearMap.BilinForm ℝ V} {P : Fin q → Module.End ℝ V}
    (hP : IsSymmetricCliffordSystem B P) (hq : 2 ≤ q) (i : Fin q) :
    LinearMap.trace ℝ V (P i) = 0 := by
  obtain ⟨j, hij⟩ : ∃ j : Fin q, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [h0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  have hconj : P j ∘ₗ (P i ∘ₗ P j) = -P i := by
    rw [hP.comp_anticomm hij.symm, LinearMap.comp_neg, ← LinearMap.comp_assoc, hP.comp_self,
      LinearMap.id_comp]
  have htr1 : LinearMap.trace ℝ V (P j ∘ₗ (P i ∘ₗ P j)) = LinearMap.trace ℝ V (P i) := by
    have hcomm := LinearMap.trace_mul_comm ℝ (P j) (P i * P j)
    simp only [Module.End.mul_eq_comp] at hcomm
    rw [hcomm, LinearMap.comp_assoc, hP.comp_self, LinearMap.comp_id]
  rw [hconj, map_neg] at htr1
  linarith

end BasicAPI

/-! #### Bott mod-8 periodicity reduction for the Radon--Hurwitz upper bound -/

section UpperBound

/-- Private mixed Clifford family of $r$ involutions ($P_i^2 = \mathrm{id}$) and $s$ complex
structures ($J_j^2 = -\mathrm{id}$), all pairwise anticommuting. -/
private def IsMixedClifford {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}
    (P : Fin r → Module.End ℝ V) (J : Fin s → Module.End ℝ V) : Prop :=
  (∀ i j : Fin r, P i ∘ₗ P j + P j ∘ₗ P i = if i = j then (2 : ℝ) • LinearMap.id else 0) ∧
    (∀ i j : Fin s, J i ∘ₗ J j + J j ∘ₗ J i = if i = j then (-2 : ℝ) • LinearMap.id else 0) ∧
    ∀ (i : Fin r) (j : Fin s), P i ∘ₗ J j + J j ∘ₗ P i = 0

private lemma isMixedClifford_mono {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r r' s s' : ℕ} (hr : r' ≤ r) (hs : s' ≤ s)
    {P : Fin r → Module.End ℝ V} {J : Fin s → Module.End ℝ V}
    (h : IsMixedClifford P J) :
    IsMixedClifford (fun i ↦ P (Fin.castLE hr i)) (fun j ↦ J (Fin.castLE hs j)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ h.2.2 _ _⟩
  · simpa [Fin.ext_iff] using h.1 (Fin.castLE hr i) (Fin.castLE hr j)
  · simpa [Fin.ext_iff] using h.2.1 (Fin.castLE hs i) (Fin.castLE hs j)

private lemma comp_self_of_add_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Module.End ℝ V} {c : ℝ} (h : E ∘ₗ E + E ∘ₗ E = (2 * c) • LinearMap.id) :
    E ∘ₗ E = c • LinearMap.id := by
  rw [← two_smul ℝ (E ∘ₗ E), mul_smul] at h
  exact smul_right_injective (Module.End ℝ V) (two_ne_zero' ℝ) h

private lemma comp_self_neg_of_add_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Module.End ℝ V} (h : E ∘ₗ E + E ∘ₗ E = (-2 : ℝ) • LinearMap.id) :
    E ∘ₗ E = (-1 : ℝ) • LinearMap.id :=
  comp_self_of_add_eq_smul (c := -1) (by rw [show (2 : ℝ) * (-1) = -2 by norm_num]; exact h)

/-- An involution $E^2 = \mathrm{id}$ anticommuting with $F$ ($F^2 = c \cdot \mathrm{id}$,
$c \neq 0$) splits $V$ into $\pm 1$-eigenspaces of equal dimension. -/
private lemma involution_split_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {E F : Module.End ℝ V} {c : ℝ} (hc : c ≠ 0)
    (hE : E ∘ₗ E = LinearMap.id) (hF : F ∘ₗ F = c • LinearMap.id)
    (hEF : E ∘ₗ F + F ∘ₗ E = 0) :
    Module.finrank ℝ V = 2 * Module.finrank ℝ (LinearMap.ker (E - LinearMap.id)) := by
  set Vp := LinearMap.ker (E - LinearMap.id)
  set Vm := LinearMap.ker (E + LinearMap.id)
  have hE_apply : ∀ x : V, E (E x) = x := DFunLike.congr_fun hE
  have hF_apply : ∀ x : V, F (F x) = c • x := DFunLike.congr_fun hF
  have hEF_apply : ∀ x : V, E (F x) = -F (E x) := fun x ↦
    eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hEF x)
  have hdisj : Vp ⊓ Vm = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxp, hxm⟩
    have h1 : E x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hxp)
    have h2 : E x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hxm)
    have h3 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (h1.symm.trans h2)
    exact (smul_eq_zero.mp h3).resolve_left (two_ne_zero' ℝ)
  have hsup : Vp ⊔ Vm = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxp : (1 / 2 : ℝ) • (x + E x) ∈ Vp := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add,
        hE_apply, add_comm (E x) x, sub_self]
    have hxm : (1 / 2 : ℝ) • (x - E x) ∈ Vm := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub,
        hE_apply]
      module
    have hsum : (1 / 2 : ℝ) • (x + E x) + (1 / 2 : ℝ) • (x - E x) = x := by module
    exact hsum ▸ Submodule.add_mem_sup hxp hxm
  let eqv : Vp ≃ₗ[ℝ] Vm :=
    { toFun := fun x ↦ ⟨F x.1, by
        have hx : E x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, hEF_apply, hx,
          neg_add_cancel]⟩
      map_add' := fun x y ↦ by ext; exact map_add F x.1 y.1
      map_smul' := fun r x ↦ by ext; exact map_smul F r x.1
      invFun := fun y ↦ ⟨c⁻¹ • F y.1, by
        have hy : E y.1 = -y.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp y.2)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, hEF_apply, hy,
          map_neg, neg_neg, sub_self]⟩
      left_inv := fun x ↦ by ext; simp [hF_apply, smul_smul, inv_mul_cancel₀ hc]
      right_inv := fun y ↦ by ext; simp [hF_apply, smul_smul, inv_mul_cancel₀ hc] }
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
  rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, ← eqv.finrank_eq] at hdim
  omega

private def restrictKer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E X : Module.End ℝ V) (hcomm : E ∘ₗ X = X ∘ₗ E) :
    Module.End ℝ (LinearMap.ker (E - LinearMap.id)) :=
  X.restrict fun v hv ↦ by
    have hv' : E v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    have hc : E (X v) = X (E v) := DFunLike.congr_fun hcomm v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hc, hv', sub_self]

private lemma restrictKer_comp_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E X Y : Module.End ℝ V} (hX : E ∘ₗ X = X ∘ₗ E) (hY : E ∘ₗ Y = Y ∘ₗ E) (c : ℝ)
    (hXY : X ∘ₗ Y + Y ∘ₗ X = c • LinearMap.id) :
    restrictKer E X hX ∘ₗ restrictKer E Y hY +
      restrictKer E Y hY ∘ₗ restrictKer E X hX = c • LinearMap.id := by
  ext ⟨v, _⟩
  exact DFunLike.congr_fun hXY v

private lemma comm_comp_pair_of_anticomm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E F X : Module.End ℝ V} (hE : E ∘ₗ E = LinearMap.id)
    (hEF : E ∘ₗ F + F ∘ₗ E = 0) (hEX : E ∘ₗ X + X ∘ₗ E = 0) :
    E ∘ₗ (E ∘ₗ F ∘ₗ X) = (E ∘ₗ F ∘ₗ X) ∘ₗ E := by
  ext v
  have hE_v : ∀ w, E (E w) = w := DFunLike.congr_fun hE
  have hFE : ∀ w, F (E w) = -E (F w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hEF w)
  have hXE : ∀ w, X (E w) = -E (X w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hEX w)
  simp [hE_v, hXE, hFE]

private lemma anticomm_twist {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E F X Y : Module.End ℝ V} {c : ℝ}
    (hE : E ∘ₗ E = LinearMap.id) (hF : F ∘ₗ F = c • LinearMap.id)
    (hEF : E ∘ₗ F + F ∘ₗ E = 0)
    (hEX : E ∘ₗ X + X ∘ₗ E = 0) (hFX : F ∘ₗ X + X ∘ₗ F = 0)
    (hEY : E ∘ₗ Y + Y ∘ₗ E = 0) (hFY : F ∘ₗ Y + Y ∘ₗ F = 0) :
    (E ∘ₗ F ∘ₗ X) ∘ₗ (E ∘ₗ F ∘ₗ Y) + (E ∘ₗ F ∘ₗ Y) ∘ₗ (E ∘ₗ F ∘ₗ X) =
      (-c) • (X ∘ₗ Y + Y ∘ₗ X) := by
  ext v
  have hE_v : ∀ w, E (E w) = w := DFunLike.congr_fun hE
  have hF_v : ∀ w, F (F w) = c • w := DFunLike.congr_fun hF
  have hEF_v : ∀ w, E (F w) = -F (E w) := fun w ↦
    eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hEF w)
  have hXE : ∀ w, X (E w) = -E (X w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hEX w)
  have hXF : ∀ w, X (F w) = -F (X w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hFX w)
  have hYE : ∀ w, Y (E w) = -E (Y w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hEY w)
  have hYF : ∀ w, Y (F w) = -F (Y w) := fun w ↦
    eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hFY w)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hXE, hXF, hYE, hYF,
    map_neg, neg_neg, hEF_v, hE_v, hF_v, map_smul]
  module

/-- Signature swap $(r + 2, s) \mapsto (s, r)$ halving dimension. -/
private lemma step_two_pos.{u} {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s : ℕ} {P : Fin (r + 2) → Module.End ℝ V} {J : Fin s → Module.End ℝ V}
    (h : IsMixedClifford P J) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : FiniteDimensional ℝ W)
      (P' : Fin s → Module.End ℝ W) (J' : Fin r → Module.End ℝ W),
      Module.finrank ℝ V = 2 * Module.finrank ℝ W ∧ IsMixedClifford P' J' := by
  set E := P 0
  set F := P 1
  have hE1 : E ∘ₗ E = (1 : ℝ) • LinearMap.id :=
    comp_self_of_add_eq_smul (c := 1) (by simpa using h.1 0 0)
  have hE : E ∘ₗ E = LinearMap.id := by rwa [one_smul] at hE1
  have hF : F ∘ₗ F = (1 : ℝ) • LinearMap.id :=
    comp_self_of_add_eq_smul (c := 1) (by simpa using h.1 1 1)
  have hEF : E ∘ₗ F + F ∘ₗ E = 0 := by simpa using h.1 0 1
  have hdim := involution_split_finrank one_ne_zero hE hF hEF
  let W : Type u := ↥(LinearMap.ker (E - LinearMap.id))
  have hEJ : ∀ j : Fin s, E ∘ₗ J j + J j ∘ₗ E = 0 := fun j ↦ h.2.2 0 j
  have hFJ : ∀ j : Fin s, F ∘ₗ J j + J j ∘ₗ F = 0 := fun j ↦ h.2.2 1 j
  have hEP : ∀ i : Fin r, E ∘ₗ P i.succ.succ + P i.succ.succ ∘ₗ E = 0 := fun i ↦ by
    simpa [Fin.ext_iff] using h.1 0 i.succ.succ
  have hFP : ∀ i : Fin r, F ∘ₗ P i.succ.succ + P i.succ.succ ∘ₗ F = 0 := fun i ↦ by
    simpa [Fin.ext_iff] using h.1 1 i.succ.succ
  let P' : Fin s → Module.End ℝ W := fun j ↦
    restrictKer E (E ∘ₗ F ∘ₗ J j) (comm_comp_pair_of_anticomm hE hEF (hEJ j))
  let J' : Fin r → Module.End ℝ W := fun i ↦
    restrictKer E (E ∘ₗ F ∘ₗ P i.succ.succ) (comm_comp_pair_of_anticomm hE hEF (hEP i))
  refine ⟨W, inferInstance, inferInstance, inferInstance, P', J', hdim, ?_, ?_, ?_⟩
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEJ i) (hFJ i) (hEJ j) (hFJ j)
    rw [h.2.1 i j] at ht
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, smul_smul, neg_mul, one_mul, neg_neg] at ht ⊢
      exact restrictKer_comp_add _ _ 2 ht
    · simp only [hij, ↓reduceIte, smul_zero] at ht ⊢
      simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEP i) (hFP i) (hEP j) (hFP j)
    have hPij := h.1 i.succ.succ j.succ.succ
    simp only [Fin.succ_inj] at hPij
    rw [hPij] at ht
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, smul_smul, neg_mul, one_mul] at ht ⊢
      exact restrictKer_comp_add _ _ (-2) ht
    · simp only [hij, ↓reduceIte, smul_zero] at ht ⊢
      simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEJ i) (hFJ i) (hEP j) (hFP j)
    have hJP : J i ∘ₗ P j.succ.succ + P j.succ.succ ∘ₗ J i = 0 := by
      rw [add_comm]; exact h.2.2 j.succ.succ i
    rw [hJP, smul_zero] at ht
    simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)

/-- Hyperbolic plane reduction $(r + 1, s + 1) \mapsto (r, s)$ halving dimension. -/
private lemma step_one_one.{u} {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s : ℕ} {P : Fin (r + 1) → Module.End ℝ V} {J : Fin (s + 1) → Module.End ℝ V}
    (h : IsMixedClifford P J) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : FiniteDimensional ℝ W)
      (P' : Fin r → Module.End ℝ W) (J' : Fin s → Module.End ℝ W),
      Module.finrank ℝ V = 2 * Module.finrank ℝ W ∧ IsMixedClifford P' J' := by
  set E := P 0
  set F := J 0
  have hE1 : E ∘ₗ E = (1 : ℝ) • LinearMap.id :=
    comp_self_of_add_eq_smul (c := 1) (by simpa using h.1 0 0)
  have hE : E ∘ₗ E = LinearMap.id := by rwa [one_smul] at hE1
  have hF : F ∘ₗ F = (-1 : ℝ) • LinearMap.id :=
    comp_self_of_add_eq_smul (c := -1) (by simpa using h.2.1 0 0)
  have hEF : E ∘ₗ F + F ∘ₗ E = 0 := h.2.2 0 0
  have hdim := involution_split_finrank (neg_ne_zero.mpr one_ne_zero) hE hF hEF
  let W : Type u := ↥(LinearMap.ker (E - LinearMap.id))
  have hEP : ∀ i : Fin r, E ∘ₗ P i.succ + P i.succ ∘ₗ E = 0 := fun i ↦ by
    simpa [Fin.ext_iff] using h.1 0 i.succ
  have hFP : ∀ i : Fin r, F ∘ₗ P i.succ + P i.succ ∘ₗ F = 0 := fun i ↦ by
    rw [add_comm]; exact h.2.2 i.succ 0
  have hEJ : ∀ j : Fin s, E ∘ₗ J j.succ + J j.succ ∘ₗ E = 0 := fun j ↦ h.2.2 0 j.succ
  have hFJ : ∀ j : Fin s, F ∘ₗ J j.succ + J j.succ ∘ₗ F = 0 := fun j ↦ by
    simpa [Fin.ext_iff] using h.2.1 0 j.succ
  let P' : Fin r → Module.End ℝ W := fun i ↦
    restrictKer E (E ∘ₗ F ∘ₗ P i.succ) (comm_comp_pair_of_anticomm hE hEF (hEP i))
  let J' : Fin s → Module.End ℝ W := fun j ↦
    restrictKer E (E ∘ₗ F ∘ₗ J j.succ) (comm_comp_pair_of_anticomm hE hEF (hEJ j))
  refine ⟨W, inferInstance, inferInstance, inferInstance, P', J', hdim, ?_, ?_, ?_⟩
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEP i) (hFP i) (hEP j) (hFP j)
    have hPij := h.1 i.succ j.succ
    simp only [Fin.succ_inj] at hPij
    rw [hPij, neg_neg, one_smul] at ht
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at ht ⊢
      exact restrictKer_comp_add _ _ 2 ht
    · simp only [hij, ↓reduceIte] at ht ⊢
      simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEJ i) (hFJ i) (hEJ j) (hFJ j)
    have hJij := h.2.1 i.succ j.succ
    simp only [Fin.succ_inj] at hJij
    rw [hJij, neg_neg, one_smul] at ht
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at ht ⊢
      exact restrictKer_comp_add _ _ (-2) ht
    · simp only [hij, ↓reduceIte] at ht ⊢
      simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)
  · intro i j
    have ht := anticomm_twist hE hF hEF (hEP i) (hFP i) (hEJ j) (hFJ j)
    rw [h.2.2 i.succ j.succ, smul_zero] at ht
    simpa using restrictKer_comp_add _ _ 0 (by simpa using ht)

/-- Same-space signature conversion $(0, s + 4) \mapsto (4, s)$ via products of three
anticommuting complex structures. -/
private lemma step_four_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : ℕ} {P : Fin 0 → Module.End ℝ V} {J : Fin (s + 4) → Module.End ℝ V}
    (h : IsMixedClifford P J) :
    ∃ (P' : Fin 4 → Module.End ℝ V) (J' : Fin s → Module.End ℝ V),
      IsMixedClifford P' J' := by
  let T : Fin 4 → Module.End ℝ V := fun a ↦ J ⟨a.1, by omega⟩
  have hsq : ∀ a : Fin 4, ∀ v : V, T a (T a v) = -v := fun a v ↦ by
    have ha0 := h.2.1 ⟨a.1, by omega⟩ ⟨a.1, by omega⟩
    simp only [↓reduceIte] at ha0
    simpa [T] using DFunLike.congr_fun (comp_self_neg_of_add_eq ha0) v
  have hT_anti : ∀ {a b : Fin 4}, a ≠ b → ∀ v : V, T a (T b v) = -T b (T a v) := by
    intro a b hab v
    have hab' : (⟨a.1, by omega⟩ : Fin (s + 4)) ≠ ⟨b.1, by omega⟩ := by
      simpa [Fin.ext_iff] using hab
    have hab0 := h.2.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    simp only [hab', ↓reduceIte] at hab0
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hab0 v)
  have h10 : ∀ v : V, T 1 (T 0 v) = -T 0 (T 1 v) := hT_anti (by decide)
  have h20 : ∀ v : V, T 2 (T 0 v) = -T 0 (T 2 v) := hT_anti (by decide)
  have h21 : ∀ v : V, T 2 (T 1 v) = -T 1 (T 2 v) := hT_anti (by decide)
  have h30 : ∀ v : V, T 3 (T 0 v) = -T 0 (T 3 v) := hT_anti (by decide)
  have h31 : ∀ v : V, T 3 (T 1 v) = -T 1 (T 3 v) := hT_anti (by decide)
  have h32 : ∀ v : V, T 3 (T 2 v) = -T 2 (T 3 v) := hT_anti (by decide)
  let P' : Fin 4 → Module.End ℝ V
    | 0 => T 0 ∘ₗ T 1 ∘ₗ T 2
    | 1 => T 0 ∘ₗ T 1 ∘ₗ T 3
    | 2 => T 0 ∘ₗ T 2 ∘ₗ T 3
    | 3 => T 1 ∘ₗ T 2 ∘ₗ T 3
  let J' : Fin s → Module.End ℝ V := fun k ↦ J ⟨k.1 + 4, by omega⟩
  refine ⟨P', J', fun u w ↦ ?_, fun u w ↦ ?_, fun u k ↦ ?_⟩
  · by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte]
      fin_cases u <;>
        (ext v; simp only [P', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.id_apply, hsq, h10, h20, h21, h30, h31, h32, map_neg, neg_neg]; module)
    · simp only [huw, ↓reduceIte]
      fin_cases u <;> fin_cases w <;>
        first
        | exact absurd rfl huw
        | (ext v; simp only [P', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
            hsq, h10, h20, h21, h30, h31, h32, map_neg, neg_neg]; module)
  · simpa [J', Fin.ext_iff] using h.2.1 ⟨u.1 + 4, by omega⟩ ⟨w.1 + 4, by omega⟩
  · have hTJ : ∀ (a : Fin 4) (v : V), T a (J' k v) = -J' k (T a v) := by
      intro a v
      have hne : (⟨a.1, by omega⟩ : Fin (s + 4)) ≠ ⟨k.1 + 4, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h0 := h.2.1 ⟨a.1, by omega⟩ ⟨k.1 + 4, by omega⟩
      simp only [hne, ↓reduceIte] at h0
      exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h0 v)
    fin_cases u <;> ext v <;>
      simp only [P', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        hTJ, map_neg, neg_neg] <;>
      abel

/-- Bott mod-8 step $(m + 8, 0) \mapsto (m, 0)$ dividing $\dim_{\mathbb{R}} V$ by $16$. -/
private lemma step_eight_pos.{u} {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} {P : Fin (m + 8) → Module.End ℝ V}
    (h : IsMixedClifford P (Fin.elim0 : Fin 0 → Module.End ℝ V)) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : FiniteDimensional ℝ W)
      (P' : Fin m → Module.End ℝ W),
      Module.finrank ℝ V = 16 * Module.finrank ℝ W ∧
        IsMixedClifford P' (Fin.elim0 : Fin 0 → Module.End ℝ W) := by
  obtain ⟨V₁, _, _, _, P₁, J₁, hd1, h1⟩ := step_two_pos (r := m + 6) (s := 0) h
  obtain ⟨P₂, J₂, h2⟩ := step_four_neg (s := m + 2) h1
  obtain ⟨V₂, _, _, _, P₃, J₃, hd2, h3⟩ := step_one_one (r := 3) (s := m + 1) h2
  obtain ⟨V₃, _, _, _, P₄, J₄, hd3, h4⟩ := step_one_one (r := 2) (s := m) h3
  obtain ⟨V₄, _, _, _, P₅, _, hd4, h5⟩ := step_two_pos (r := 0) (s := m) h4
  refine ⟨V₄, inferInstance, inferInstance, inferInstance, P₅, by omega, ?_⟩
  exact ⟨h5.1, fun i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩

/-- Wrapper equipping a real vector space having $J^2 = -\mathrm{id}$ with a $\mathbb{C}$-module
structure. -/
@[ext, nolint unusedArguments]
private structure ComplexCarrier {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : Module.End ℝ U) where
  val : U

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J : Module.End ℝ U) :
    AddCommGroup (ComplexCarrier J) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext; exact zero_smul _ _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := by ext; exact zero_smul _ _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J : Module.End ℝ U) :
    Module ℝ (ComplexCarrier J) where
  smul r a := ⟨r • a.val⟩
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J : Module.End ℝ U)
    [hJ : Fact (J ∘ₗ J = (-1 : ℝ) • LinearMap.id)] :
    Module ℂ (ComplexCarrier J) where
  smul z a := ⟨z.re • a.val + z.im • J a.val⟩
  one_smul a := by ext; change (1 : ℂ).re • a.val + (1 : ℂ).im • J a.val = a.val; simp
  mul_smul z w a := by
    ext
    have hJ_v : ∀ u : U, J (J u) = -u := fun u ↦ by simpa using DFunLike.congr_fun hJ.out u
    change (z * w).re • a.val + (z * w).im • J a.val =
      z.re • (w.re • a.val + w.im • J a.val) + z.im • J (w.re • a.val + w.im • J a.val)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ_v, smul_add, smul_neg,
      smul_smul]
    module
  smul_zero z := by ext; change z.re • (0 : U) + z.im • J 0 = 0; simp
  smul_add z a b := by
    ext
    change z.re • (a.val + b.val) + z.im • J (a.val + b.val) =
      (z.re • a.val + z.im • J a.val) + (z.re • b.val + z.im • J b.val)
    rw [map_add]
    module
  add_smul z w a := by
    ext
    change (z + w).re • a.val + (z + w).im • J a.val =
      (z.re • a.val + z.im • J a.val) + (w.re • a.val + w.im • J a.val)
    simp only [Complex.add_re, Complex.add_im]
    module
  zero_smul a := by ext; change (0 : ℂ).re • a.val + (0 : ℂ).im • J a.val = 0; simp

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J : Module.End ℝ U)
    [Fact (J ∘ₗ J = (-1 : ℝ) • LinearMap.id)] :
    IsScalarTower ℝ ℂ (ComplexCarrier J) where
  smul_assoc r z a := by
    ext
    change (r • z).re • a.val + (r • z).im • J a.val =
      r • (z.re • a.val + z.im • J a.val)
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    module

private lemma two_dvd_finrank_of_sq_neg_id {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : Module.End ℝ U) (hJ : J ∘ₗ J = (-1 : ℝ) • LinearMap.id) :
    2 ∣ Module.finrank ℝ U := by
  have : Fact (J ∘ₗ J = (-1 : ℝ) • LinearMap.id) := ⟨hJ⟩
  let eqv : ComplexCarrier J ≃ₗ[ℝ] U :=
    { toFun := fun a ↦ a.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h2 : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  have hmul := Module.finrank_mul_finrank ℝ ℂ (ComplexCarrier J)
  rw [h2, eqv.finrank_eq] at hmul
  exact ⟨Module.finrank ℂ (ComplexCarrier J), hmul.symm⟩

/-- Wrapper equipping a real vector space having anticommuting $J_1^2 = J_2^2 = -\mathrm{id}$ with
a left `Quaternion ℝ`-module structure. -/
@[ext, nolint unusedArguments]
private structure QuatCarrier {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J₁ J₂ : Module.End ℝ U) where
  val : U

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J₁ J₂ : Module.End ℝ U) :
    AddCommGroup (QuatCarrier J₁ J₂) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext; exact zero_smul _ _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := by ext; exact zero_smul _ _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J₁ J₂ : Module.End ℝ U) :
    Module ℝ (QuatCarrier J₁ J₂) where
  smul r a := ⟨r • a.val⟩
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J₁ J₂ : Module.End ℝ U)
    [hf : Fact (J₁ ∘ₗ J₁ = (-1 : ℝ) • LinearMap.id ∧
      J₂ ∘ₗ J₂ = (-1 : ℝ) • LinearMap.id ∧ J₁ ∘ₗ J₂ + J₂ ∘ₗ J₁ = 0)] :
    Module (Quaternion ℝ) (QuatCarrier J₁ J₂) where
  smul q a := ⟨q.re • a.val + q.imI • J₁ a.val + q.imJ • J₂ a.val + q.imK • J₁ (J₂ a.val)⟩
  one_smul a := by
    ext
    change (1 : Quaternion ℝ).re • a.val + (1 : Quaternion ℝ).imI • J₁ a.val +
      (1 : Quaternion ℝ).imJ • J₂ a.val + (1 : Quaternion ℝ).imK • J₁ (J₂ a.val) = a.val
    simp
  mul_smul q r a := by
    ext
    have h1 : ∀ u : U, J₁ (J₁ u) = -u := fun u ↦ by simpa using DFunLike.congr_fun hf.out.1 u
    have h2 : ∀ u : U, J₂ (J₂ u) = -u := fun u ↦ by simpa using DFunLike.congr_fun hf.out.2.1 u
    have h12 : ∀ u : U, J₂ (J₁ u) = -J₁ (J₂ u) := fun u ↦
      eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hf.out.2.2 u)
    change (q * r).re • a.val + (q * r).imI • J₁ a.val + (q * r).imJ • J₂ a.val +
      (q * r).imK • J₁ (J₂ a.val) =
      q.re • (r.re • a.val + r.imI • J₁ a.val + r.imJ • J₂ a.val + r.imK • J₁ (J₂ a.val)) +
      q.imI • J₁ (r.re • a.val + r.imI • J₁ a.val + r.imJ • J₂ a.val +
        r.imK • J₁ (J₂ a.val)) +
      q.imJ • J₂ (r.re • a.val + r.imI • J₁ a.val + r.imJ • J₂ a.val +
        r.imK • J₁ (J₂ a.val)) +
      q.imK • J₁ (J₂ (r.re • a.val + r.imI • J₁ a.val + r.imJ • J₂ a.val +
        r.imK • J₁ (J₂ a.val)))
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      map_add, map_smul, h1, h2, h12, map_neg, neg_neg, smul_add, smul_neg, smul_smul]
    module
  smul_zero q := by
    ext
    change q.re • (0 : U) + q.imI • J₁ 0 + q.imJ • J₂ 0 + q.imK • J₁ (J₂ 0) = 0
    simp
  smul_add q a b := by
    ext
    change q.re • (a.val + b.val) + q.imI • J₁ (a.val + b.val) +
      q.imJ • J₂ (a.val + b.val) + q.imK • J₁ (J₂ (a.val + b.val)) =
      (q.re • a.val + q.imI • J₁ a.val + q.imJ • J₂ a.val + q.imK • J₁ (J₂ a.val)) +
      (q.re • b.val + q.imI • J₁ b.val + q.imJ • J₂ b.val + q.imK • J₁ (J₂ b.val))
    simp only [map_add]
    module
  add_smul q r a := by
    ext
    change (q + r).re • a.val + (q + r).imI • J₁ a.val + (q + r).imJ • J₂ a.val +
      (q + r).imK • J₁ (J₂ a.val) =
      (q.re • a.val + q.imI • J₁ a.val + q.imJ • J₂ a.val + q.imK • J₁ (J₂ a.val)) +
      (r.re • a.val + r.imI • J₁ a.val + r.imJ • J₂ a.val + r.imK • J₁ (J₂ a.val))
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
    module
  zero_smul a := by
    ext
    change (0 : Quaternion ℝ).re • a.val + (0 : Quaternion ℝ).imI • J₁ a.val +
      (0 : Quaternion ℝ).imJ • J₂ a.val + (0 : Quaternion ℝ).imK • J₁ (J₂ a.val) = 0
    simp

private instance {U : Type*} [AddCommGroup U] [Module ℝ U] (J₁ J₂ : Module.End ℝ U)
    [Fact (J₁ ∘ₗ J₁ = (-1 : ℝ) • LinearMap.id ∧
      J₂ ∘ₗ J₂ = (-1 : ℝ) • LinearMap.id ∧ J₁ ∘ₗ J₂ + J₂ ∘ₗ J₁ = 0)] :
    IsScalarTower ℝ (Quaternion ℝ) (QuatCarrier J₁ J₂) where
  smul_assoc r q a := by
    ext
    change (r • q).re • a.val + (r • q).imI • J₁ a.val + (r • q).imJ • J₂ a.val +
      (r • q).imK • J₁ (J₂ a.val) =
      r • (q.re • a.val + q.imI • J₁ a.val + q.imJ • J₂ a.val + q.imK • J₁ (J₂ a.val))
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul]
    module

private lemma four_dvd_finrank_of_quat_pair {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J₁ J₂ : Module.End ℝ U)
    (hJ₁ : J₁ ∘ₗ J₁ = (-1 : ℝ) • LinearMap.id)
    (hJ₂ : J₂ ∘ₗ J₂ = (-1 : ℝ) • LinearMap.id)
    (hanti : J₁ ∘ₗ J₂ + J₂ ∘ₗ J₁ = 0) :
    4 ∣ Module.finrank ℝ U := by
  have : Fact (J₁ ∘ₗ J₁ = (-1 : ℝ) • LinearMap.id ∧
    J₂ ∘ₗ J₂ = (-1 : ℝ) • LinearMap.id ∧ J₁ ∘ₗ J₂ + J₂ ∘ₗ J₁ = 0) := ⟨⟨hJ₁, hJ₂, hanti⟩⟩
  let eqv : QuatCarrier J₁ J₂ ≃ₗ[ℝ] U :=
    { toFun := fun a ↦ a.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let bH : Module.Basis (Fin 4) ℝ (Quaternion ℝ) :=
    QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1 : ℝ)
  have h4 : Module.finrank ℝ (Quaternion ℝ) = 4 := by
    simpa using Module.finrank_eq_card_basis bH
  have : Module.Free ℝ (Quaternion ℝ) := Module.Free.of_basis bH
  have hmul := Module.finrank_mul_finrank ℝ (Quaternion ℝ) (QuatCarrier J₁ J₂)
  rw [h4, eqv.finrank_eq] at hmul
  exact ⟨Module.finrank (Quaternion ℝ) (QuatCarrier J₁ J₂), hmul.symm⟩

private lemma two_dvd_finrank_of_mixedClifford {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {q : ℕ} (hq : 2 ≤ q) {P : Fin q → Module.End ℝ V}
    (h : IsMixedClifford P (Fin.elim0 : Fin 0 → Module.End ℝ V)) :
    2 ∣ Module.finrank ℝ V := by
  have h2 := isMixedClifford_mono hq le_rfl h
  obtain ⟨W, _, _, _, _, _, hdim, _⟩ := step_two_pos (r := 0) (s := 0) h2
  exact ⟨Module.finrank ℝ W, hdim⟩

/-- For $q \ge 2$, any finite-dimensional module carrying a symmetric Clifford system of size $q$
has even dimension. -/
theorem IsSymmetricCliffordSystem.even_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {q : ℕ} {B : LinearMap.BilinForm ℝ V} {P : Fin q → Module.End ℝ V}
    (hP : IsSymmetricCliffordSystem B P) (hq : 2 ≤ q) :
    Even (Module.finrank ℝ V) := by
  rw [even_iff_two_dvd]
  exact two_dvd_finrank_of_mixedClifford hq ⟨hP.2, fun i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩

private lemma mixedClifford_card_sub_one_le_radonHurwitz :
    ∀ (q : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      {p : ℕ}, 0 < p → 0 < q → Module.finrank ℝ V = 2 * p →
      ∀ {P : Fin q → Module.End ℝ V},
      IsMixedClifford P (Fin.elim0 : Fin 0 → Module.End ℝ V) →
      q - 1 ≤ TauCeti.radonHurwitz p := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro V _ _ _ p hp hq hdim P h
    have hquat : ∀ {W : Type _} [AddCommGroup W] [Module ℝ W]
        {P' : Fin 0 → Module.End ℝ W} {J' : Fin 2 → Module.End ℝ W},
        IsMixedClifford P' J' → 4 ∣ Module.finrank ℝ W := by
      intro W _ _ P' J' hW
      have h00 := hW.2.1 0 0; simp only [↓reduceIte] at h00
      have h11 := hW.2.1 1 1; simp only [↓reduceIte] at h11
      have h01 := hW.2.1 0 1; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h01
      exact four_dvd_finrank_of_quat_pair (J' 0) (J' 1)
        (comp_self_neg_of_add_eq h00) (comp_self_neg_of_add_eq h11) h01
    by_cases hq9 : q ≤ 9
    · interval_cases q
      · simp
      · exact TauCeti.one_le_radonHurwitz hp
      · obtain ⟨W, _, _, _, _, J', hdW, hW⟩ := step_two_pos (r := 1) (s := 0) h
        have h00 := hW.2.1 0 0; simp only [↓reduceIte] at h00
        have hdvdW := two_dvd_finrank_of_sq_neg_id (J' 0) (comp_self_neg_of_add_eq h00)
        have hev : Even p := by
          rw [even_iff_two_dvd]
          rcases hdvdW with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        exact (TauCeti.two_le_radonHurwitz_iff hp).mpr hev
      · obtain ⟨W, _, _, _, _, _, hdW, hW⟩ := step_two_pos (r := 2) (s := 0) h
        have hdvdW := hquat hW
        have hdvd4 : 4 ∣ p := by rcases hdvdW with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hval : 2 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd4
        have hmono := TauCeti.strictMono_radonHurwitzOfVal.monotone hval
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        simp only [TauCeti.radonHurwitzOfVal_two] at hmono
        omega
      · have h4 := isMixedClifford_mono (show 4 ≤ 5 by decide) le_rfl h
        obtain ⟨W, _, _, _, _, _, hdW, hW⟩ := step_two_pos (r := 2) (s := 0) h4
        have hdvdW := hquat hW
        have hdvd4 : 4 ∣ p := by rcases hdvdW with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hval : 2 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd4
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        simpa using TauCeti.strictMono_radonHurwitzOfVal.monotone hval
      · obtain ⟨W₁, _, _, _, _, _, hd1, h1⟩ := step_two_pos (r := 4) (s := 0) h
        obtain ⟨_, _, h2⟩ := step_four_neg (s := 0) h1
        obtain ⟨W₂, _, _, _, _, _, hd2, h3⟩ := step_two_pos (r := 2) (s := 0) h2
        have hdvdW := hquat h3
        have hdvd8 : 8 ∣ p := by rcases hdvdW with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hval : 3 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd8
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        have := TauCeti.strictMono_radonHurwitzOfVal.monotone hval
        simp only [TauCeti.radonHurwitzOfVal_three] at this
        omega
      · have h6 := isMixedClifford_mono (show 6 ≤ 7 by decide) le_rfl h
        obtain ⟨W₁, _, _, _, _, _, hd1, h1⟩ := step_two_pos (r := 4) (s := 0) h6
        obtain ⟨_, _, h2⟩ := step_four_neg (s := 0) h1
        obtain ⟨W₂, _, _, _, _, _, hd2, h3⟩ := step_two_pos (r := 2) (s := 0) h2
        have hdvdW := hquat h3
        have hdvd8 : 8 ∣ p := by rcases hdvdW with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hval : 3 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd8
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        have := TauCeti.strictMono_radonHurwitzOfVal.monotone hval
        simp only [TauCeti.radonHurwitzOfVal_three] at this
        omega
      · obtain ⟨W, _, _, _, _, hdW, _⟩ := step_eight_pos (m := 0) h
        have hdvd8 : 8 ∣ p := ⟨Module.finrank ℝ W, by omega⟩
        have hval : 3 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd8
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        have := TauCeti.strictMono_radonHurwitzOfVal.monotone hval
        simp only [TauCeti.radonHurwitzOfVal_three] at this
        omega
      · obtain ⟨W, _, _, _, _, hdW, _⟩ := step_eight_pos (m := 1) h
        have hdvd8 : 8 ∣ p := ⟨Module.finrank ℝ W, by omega⟩
        have hval : 3 ≤ padicValNat 2 p := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hp.ne']
          exact hdvd8
        rw [TauCeti.radonHurwitz_of_ne_zero hp.ne']
        have := TauCeti.strictMono_radonHurwitzOfVal.monotone hval
        simp only [TauCeti.radonHurwitzOfVal_three] at this
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 8 := ⟨q - 8, by omega⟩
      have hm2 : 2 ≤ m := by omega
      obtain ⟨W, _, _, _, P', hdW, hW⟩ := step_eight_pos (m := m) h
      obtain ⟨p', hp'⟩ := two_dvd_finrank_of_mixedClifford hm2 hW
      have hp_eq : p = 16 * p' := by omega
      have hp'_pos : 0 < p' := by omega
      have ihm := ih m (by omega) hp'_pos (by omega) hp' hW
      rw [hp_eq, TauCeti.radonHurwitz_mul_sixteen hp'_pos.ne']
      omega

/-- **Radon--Hurwitz upper bound for symmetric Clifford systems**: if $V$ has dimension $2p > 0$
and carries a symmetric Clifford system of size $q > 0$, then $q - 1 \le \rho(p)$. -/
theorem symmetricCliffordSystem_card_sub_one_le_radonHurwitz
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {p q : ℕ} {B : LinearMap.BilinForm ℝ V} {P : Fin q → Module.End ℝ V}
    (hp : 0 < p) (hq : 0 < q) (hdim : Module.finrank ℝ V = 2 * p)
    (hP : IsSymmetricCliffordSystem B P) :
    q - 1 ≤ TauCeti.radonHurwitz p :=
  mixedClifford_card_sub_one_le_radonHurwitz q hp hq hdim
    ⟨hP.2, fun i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩

end UpperBound

/-! #### Explicit Kronecker realization of symmetric Clifford systems -/

section Existence

/-- Private symmetric Clifford matrix family predicate on $\mathbb{R}^{d \times d}$ with zero
diagonal trace. -/
private def IsSymmCliffordMat (d q : ℕ) (M : Fin q → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i : Fin q, (M i).transpose = M i) ∧
    (∀ i j : Fin q,
      M i * M j + M j * M i = if i = j then (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) ∧
    ∀ i : Fin q, Matrix.trace (M i) = 0

/-- Private skew-symmetric anticommuting matrix family predicate on $\mathbb{R}^{r \times r}$. -/
private def IsSkewCliffordMat (r k : ℕ) (J : Fin k → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i : Fin k, (J i).transpose = -J i) ∧
    ∀ i j : Fin k,
      J i * J j + J j * J i = if i = j then (-2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) else 0

/-- Flattened Kronecker product of matrices on `Fin m` and `Fin n` onto `Fin (m * n)`. -/
private def kronFin {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  Matrix.of fun u v ↦
    A (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 *
      B (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2

private lemma kronFin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (kronFin A B).transpose = kronFin A.transpose B.transpose := by
  ext u v; rfl

private lemma kronFin_neg_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin (-A) B = -kronFin A B := by
  ext u v; simp [kronFin]

private lemma kronFin_neg_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin A (-B) = -kronFin A B := by
  ext u v; simp [kronFin]

private lemma kronFin_zero_left {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin (0 : Matrix (Fin m) (Fin m) ℝ) B = 0 := by
  ext u v; simp [kronFin]

private lemma kronFin_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    kronFin A (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext u v; simp [kronFin]

private lemma kronFin_smul_left {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin (c • A) B = c • kronFin A B := by
  ext u v; simp [kronFin, mul_assoc]

private lemma kronFin_smul_right {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin A (c • B) = c • kronFin A B := by
  ext u v; simp [kronFin, mul_left_comm]

private lemma kronFin_add_left {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    kronFin (A₁ + A₂) B = kronFin A₁ B + kronFin A₂ B := by
  ext u v; simp [kronFin, add_mul]

private lemma kronFin_add_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    kronFin A (B₁ + B₂) = kronFin A B₁ + kronFin A B₂ := by
  ext u v; simp [kronFin, mul_add]

private lemma kronFin_one {m n : ℕ} :
    kronFin (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext u v
  simp only [kronFin, Matrix.of_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · have hp : finProdFinEquiv.symm u ≠ finProdFinEquiv.symm v :=
      fun heq ↦ h (finProdFinEquiv.symm.injective heq)
    simp only [h, ↓reduceIte]
    by_cases h1 : (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1
    · have h2 : (finProdFinEquiv.symm u).2 ≠ (finProdFinEquiv.symm v).2 :=
        fun h2 ↦ hp (Prod.ext h1 h2)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private lemma kronFin_mul {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  ext u v
  simp only [Matrix.mul_apply, kronFin, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma kronFin_trace {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (kronFin A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, kronFin, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul_sum]

private lemma isSymmCliffordMat_reindex {d d' q : ℕ} (hd : d = d')
    {M : Fin q → Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmCliffordMat d q M) :
    ∃ M' : Fin q → Matrix (Fin d') (Fin d') ℝ, IsSymmCliffordMat d' q M' := by
  subst hd; exact ⟨M, hM⟩

private def matZ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private def matX2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

private def matJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma mat2_props :
    matZ2.transpose = matZ2 ∧ matX2.transpose = matX2 ∧ matJ2.transpose = -matJ2 ∧
    matZ2 * matZ2 = 1 ∧ matX2 * matX2 = 1 ∧ matJ2 * matJ2 = -1 ∧
    matZ2 * matX2 + matX2 * matZ2 = 0 ∧
    matZ2 * matJ2 + matJ2 * matZ2 = 0 ∧
    matX2 * matJ2 + matJ2 * matX2 = 0 ∧
    Matrix.trace matZ2 = 0 ∧ Matrix.trace matX2 = 0 ∧ Matrix.trace matJ2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matZ2]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matX2]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matJ2]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matZ2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matX2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [matJ2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matZ2, matX2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matZ2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matX2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matZ2]
  · simp [Matrix.trace, Matrix.diag, matX2]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matJ2]

/-- Construct $k + 2$ symmetric Clifford matrices of size $2r \times 2r$ from $k$ skew-symmetric
Clifford matrices of size $r \times r$. -/
private lemma symmCliffordMat_of_skew {r k : ℕ} {J : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hJ : IsSkewCliffordMat r k J) :
    ∃ M : Fin (k + 2) → Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ,
      IsSymmCliffordMat (2 * r) (k + 2) M := by
  rcases mat2_props with ⟨hZt, hXt, hJt, hZ2, hX2, hJ2, hZX, hZJ, hXJ, htrZ, htrX, htrJ⟩
  let M : Fin ((k + 1) + 1) → Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
    Fin.cases (kronFin matZ2 1) (Fin.cases (kronFin matX2 1) fun a ↦ kronFin matJ2 (J a))
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    refine i.cases ?_ fun i ↦ i.cases ?_ fun a ↦ ?_
    · dsimp only [M]; simp only [Fin.cases_zero, kronFin_transpose, hZt, Matrix.transpose_one]
    · dsimp only [M]; simp only [Fin.cases_succ, Fin.cases_zero, kronFin_transpose, hXt,
        Matrix.transpose_one]
    · dsimp only [M]; simp only [Fin.cases_succ, kronFin_transpose, hJt, hJ.1, kronFin_neg_left,
        kronFin_neg_right, neg_neg]
  · intro i j
    refine i.cases ?_ fun i ↦ i.cases ?_ fun a ↦ ?_
    · refine j.cases ?_ fun j ↦ j.cases ?_ fun b ↦ ?_
      · dsimp only [M]; rw [Fin.cases_zero, kronFin_mul, hZ2, mul_one, kronFin_one, ← two_smul ℝ]
        simp only [↓reduceIte]
      · have hne : (0 : Fin ((k + 1) + 1)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
        dsimp only [M]
        rw [Fin.cases_zero, Fin.cases_succ, Fin.cases_zero, kronFin_mul, kronFin_mul, mul_one,
          ← kronFin_add_left, hZX, kronFin_zero_left]
        simp only [hne, ↓reduceIte]
      · have hne : (0 : Fin ((k + 1) + 1)) ≠ b.succ.succ := (Fin.succ_ne_zero _).symm
        dsimp only [M]
        rw [Fin.cases_zero, Fin.cases_succ, Fin.cases_succ, kronFin_mul, kronFin_mul, one_mul,
          mul_one, ← kronFin_add_left, hZJ, kronFin_zero_left]
        simp only [hne, ↓reduceIte]
    · refine j.cases ?_ fun j ↦ j.cases ?_ fun b ↦ ?_
      · have hne : (Fin.succ 0 : Fin ((k + 1) + 1)) ≠ 0 := Fin.succ_ne_zero _
        dsimp only [M]
        rw [Fin.cases_zero, Fin.cases_succ, Fin.cases_zero, kronFin_mul, kronFin_mul, mul_one,
          ← kronFin_add_left, add_comm, hZX, kronFin_zero_left]
        simp only [hne, ↓reduceIte]
      · dsimp only [M]
        rw [Fin.cases_succ, Fin.cases_zero, kronFin_mul, hX2, mul_one, kronFin_one, ← two_smul ℝ]
        simp only [↓reduceIte]
      · have hne : (Fin.succ 0 : Fin ((k + 1) + 1)) ≠ b.succ.succ :=
          fun h ↦ Fin.succ_ne_zero b (Fin.succ_inj.mp h).symm
        dsimp only [M]
        rw [Fin.cases_succ, Fin.cases_zero, Fin.cases_succ, Fin.cases_succ, kronFin_mul,
          kronFin_mul, one_mul, mul_one, ← kronFin_add_left, hXJ, kronFin_zero_left]
        simp only [hne, ↓reduceIte]
    · refine j.cases ?_ fun j ↦ j.cases ?_ fun b ↦ ?_
      · have hne : (a.succ.succ : Fin ((k + 1) + 1)) ≠ 0 := Fin.succ_ne_zero _
        dsimp only [M]
        rw [Fin.cases_zero, Fin.cases_succ, Fin.cases_succ, kronFin_mul, kronFin_mul, one_mul,
          mul_one, ← kronFin_add_left, add_comm, hZJ, kronFin_zero_left]
        simp only [hne, ↓reduceIte]
      · have hne : (a.succ.succ : Fin ((k + 1) + 1)) ≠ Fin.succ 0 :=
          fun h ↦ Fin.succ_ne_zero a (Fin.succ_inj.mp h)
        dsimp only [M]
        simp only [Fin.cases_succ, Fin.cases_zero]
        rw [kronFin_mul, kronFin_mul, one_mul, mul_one, ← kronFin_add_left, add_comm, hXJ,
          kronFin_zero_left]
        simp only [hne, ↓reduceIte]
      · dsimp only [M]
        simp only [Fin.cases_succ]
        rw [kronFin_mul, kronFin_mul, hJ2, ← kronFin_add_right, hJ.2 a b]
        simp only [Fin.succ_inj]
        by_cases hab : a = b
        · rw [hab]
          simp only [↓reduceIte, neg_smul, kronFin_neg_left, kronFin_neg_right,
            kronFin_smul_right, kronFin_one, smul_neg, neg_neg]
        · simp only [hab, ↓reduceIte, kronFin_zero_right]
  · intro i
    refine i.cases ?_ fun i ↦ i.cases ?_ fun a ↦ ?_
    · dsimp only [M]; rw [Fin.cases_zero, kronFin_trace, htrZ, zero_mul]
    · dsimp only [M]; rw [Fin.cases_succ, Fin.cases_zero, kronFin_trace, htrX, zero_mul]
    · dsimp only [M]; rw [Fin.cases_succ, Fin.cases_succ, kronFin_trace, htrJ, zero_mul]

private def skewL4 : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ
  | 0 => kronFin matJ2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 1 => kronFin matX2 matJ2
  | 2 => kronFin matZ2 matJ2

private lemma skewL4_spec : IsSkewCliffordMat (2 * 2) 3 skewL4 := by
  rcases mat2_props with ⟨hZt, hXt, hJt, hZ2, hX2, hJ2, hZX, hZJ, hXJ, _, _, _⟩
  have hZXc : matX2 * matZ2 + matZ2 * matX2 = 0 := by rw [add_comm]; exact hZX
  have hZJc : matJ2 * matZ2 + matZ2 * matJ2 = 0 := by rw [add_comm]; exact hZJ
  have hXJc : matJ2 * matX2 + matX2 * matJ2 = 0 := by rw [add_comm]; exact hXJ
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;>
      simp only [skewL4, kronFin_transpose, Matrix.transpose_one, hZt, hXt, hJt,
        kronFin_neg_left, kronFin_neg_right]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      fin_cases i <;>
        simp only [skewL4, kronFin_mul, mul_one, hZ2, hX2, hJ2, kronFin_neg_left,
          kronFin_neg_right, kronFin_one, neg_smul, two_smul, neg_add]
    · simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp only [skewL4, kronFin_mul, one_mul, mul_one, hJ2, ← kronFin_add_left,
            hZX, hZXc, hZJ, hZJc, hXJ, hXJc, kronFin_zero_left]

private def skewR4 : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ
  | 0 => kronFin (1 : Matrix (Fin 2) (Fin 2) ℝ) matJ2
  | 1 => kronFin matJ2 matX2
  | 2 => kronFin matJ2 matZ2

private lemma skewR4_spec : IsSkewCliffordMat (2 * 2) 3 skewR4 := by
  rcases mat2_props with ⟨hZt, hXt, hJt, hZ2, hX2, hJ2, hZX, hZJ, hXJ, _, _, _⟩
  have hZXc : matX2 * matZ2 + matZ2 * matX2 = 0 := by rw [add_comm]; exact hZX
  have hZJc : matJ2 * matZ2 + matZ2 * matJ2 = 0 := by rw [add_comm]; exact hZJ
  have hXJc : matJ2 * matX2 + matX2 * matJ2 = 0 := by rw [add_comm]; exact hXJ
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;>
      simp only [skewR4, kronFin_transpose, Matrix.transpose_one, hZt, hXt, hJt,
        kronFin_neg_left, kronFin_neg_right]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      fin_cases i <;>
        simp only [skewR4, kronFin_mul, mul_one, hZ2, hX2, hJ2, kronFin_neg_left,
          kronFin_neg_right, kronFin_one, neg_smul, two_smul, neg_add]
    · simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp only [skewR4, kronFin_mul, one_mul, mul_one, hJ2, ← kronFin_add_right,
            hZX, hZXc, hZJ, hZJc, hXJ, hXJc, kronFin_zero_right]

private lemma skewCliffordMat_three :
    ∃ L : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ, IsSkewCliffordMat 4 3 L :=
  ⟨skewL4, skewL4_spec⟩

private lemma skewCliffordMat_seven :
    ∃ J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ, IsSkewCliffordMat 8 7 J := by
  rcases mat2_props with ⟨hZt, hXt, hJt, hZ2, hX2, hJ2, hZX, hZJ, hXJ, _, _, _⟩
  have hZXc : matX2 * matZ2 + matZ2 * matX2 = 0 := by rw [add_comm]; exact hZX
  have hZJc : matJ2 * matZ2 + matZ2 * matJ2 = 0 := by rw [add_comm]; exact hZJ
  have hXJc : matJ2 * matX2 + matX2 * matJ2 = 0 := by rw [add_comm]; exact hXJ
  have hZJ' : matZ2 * matJ2 = -matJ2 * matZ2 := by
    simpa [neg_mul] using eq_neg_of_add_eq_zero_left hZJ
  have hXJ' : matX2 * matJ2 = -matJ2 * matX2 := by
    simpa [neg_mul] using eq_neg_of_add_eq_zero_left hXJ
  have hL : IsSkewCliffordMat (2 * 2) 3 skewL4 := skewL4_spec
  have hR : IsSkewCliffordMat (2 * 2) 3 skewR4 := skewR4_spec
  have hLR : ∀ a b : Fin 3, skewL4 a * skewR4 b = skewR4 b * skewL4 a := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [skewL4, skewR4, kronFin_mul, one_mul, mul_one, hZJ', hXJ', neg_mul,
        kronFin_neg_left, kronFin_neg_right]
  let M : Fin 7 → Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℝ
    | 0 => kronFin matJ2 (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ)
    | 1 => kronFin matX2 (skewL4 0)
    | 2 => kronFin matX2 (skewL4 1)
    | 3 => kronFin matX2 (skewL4 2)
    | 4 => kronFin matZ2 (skewR4 0)
    | 5 => kronFin matZ2 (skewR4 1)
    | 6 => kronFin matZ2 (skewR4 2)
  have hM : IsSkewCliffordMat (2 * (2 * 2)) 7 M := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;>
        simp only [M, kronFin_transpose, Matrix.transpose_one, hZt, hXt, hJt, hL.1, hR.1,
          kronFin_neg_left, kronFin_neg_right]
    · have hLs : ∀ a : Fin 3, skewL4 a * skewL4 a = -1 := fun a ↦ by
        have ha := hL.2 a a
        simp only [↓reduceIte, ← two_smul ℝ (skewL4 a * skewL4 a)] at ha
        simpa using smul_right_injective (Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (two_ne_zero' ℝ)
          (by simpa [mul_smul] using ha)
      have hRs : ∀ a : Fin 3, skewR4 a * skewR4 a = -1 := fun a ↦ by
        have ha := hR.2 a a
        simp only [↓reduceIte, ← two_smul ℝ (skewR4 a * skewR4 a)] at ha
        simpa using smul_right_injective (Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (two_ne_zero' ℝ)
          (by simpa [mul_smul] using ha)
      have hLa : ∀ {a b : Fin 3}, a ≠ b → skewL4 a * skewL4 b + skewL4 b * skewL4 a = 0 :=
        fun {a b} hab ↦ by simpa [hab] using hL.2 a b
      have hRa : ∀ {a b : Fin 3}, a ≠ b → skewR4 a * skewR4 b + skewR4 b * skewR4 a = 0 :=
        fun {a b} hab ↦ by simpa [hab] using hR.2 a b
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        fin_cases i <;>
          simp only [M, kronFin_mul, mul_one, hZ2, hX2, hJ2, hLs, hRs, kronFin_neg_left,
            kronFin_neg_right, kronFin_one, neg_smul, two_smul, neg_add]
      · simp only [hij, ↓reduceIte]
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | (simp only [M, kronFin_mul, one_mul, mul_one, hZ2, hX2];
             first
             | rw [← kronFin_add_left, hZJ, kronFin_zero_left]
             | rw [← kronFin_add_left, hZJc, kronFin_zero_left]
             | rw [← kronFin_add_left, hXJ, kronFin_zero_left]
             | rw [← kronFin_add_left, hXJc, kronFin_zero_left]
             | (rw [← kronFin_add_right, hLa, kronFin_zero_right]; decide)
             | (rw [← kronFin_add_right, hRa, kronFin_zero_right]; decide)
             | rw [hLR, ← kronFin_add_left, hZXc, kronFin_zero_left]
             | rw [hLR, ← kronFin_add_left, hZX, kronFin_zero_left])
  exact ⟨M, hM⟩

private lemma symmCliffordMat_base (c : ℕ) (hc : c < 4) :
    ∃ M : Fin (2 ^ c + 1) → Matrix (Fin (2 * 2 ^ c)) (Fin (2 * 2 ^ c)) ℝ,
      IsSymmCliffordMat (2 * 2 ^ c) (2 ^ c + 1) M := by
  interval_cases c
  · have h0 : IsSkewCliffordMat 1 0 (Fin.elim0 : Fin 0 → Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    exact symmCliffordMat_of_skew h0
  · have h1 : IsSkewCliffordMat 2 1 (fun _ ↦ matJ2) :=
      ⟨fun _ ↦ mat2_props.2.2.1, fun i j ↦ by
        rw [Subsingleton.elim i j]
        simp [mat2_props.2.2.2.2.2.1, two_smul]⟩
    exact symmCliffordMat_of_skew h1
  · obtain ⟨L, hL⟩ := skewCliffordMat_three
    exact symmCliffordMat_of_skew hL
  · obtain ⟨J7, hJ7⟩ := skewCliffordMat_seven
    exact symmCliffordMat_of_skew hJ7

private lemma symmCliffordMat_step_sixteen {d q : ℕ}
    {M : Fin q → Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmCliffordMat d q M) :
    ∃ M' : Fin (q + 8) → Matrix (Fin (16 * d)) (Fin (16 * d)) ℝ,
      IsSymmCliffordMat (16 * d) (q + 8) M' := by
  have ⟨B, hB⟩ : ∃ B : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmCliffordMat 16 9 B :=
    symmCliffordMat_base 3 (by decide)
  have hB_sq : B 8 * B 8 = 1 := by
    have h8 := hB.2.1 8 8
    simp only [↓reduceIte, ← two_smul ℝ (B 8 * B 8)] at h8
    exact smul_right_injective (Matrix (Fin 16) (Fin 16) ℝ) (two_ne_zero' ℝ) h8
  let M' : Fin (q + 8) → Matrix (Fin (16 * d)) (Fin (16 * d)) ℝ := fun i ↦
    if hi : i.1 < 8 then kronFin (B ⟨i.1, by omega⟩) 1
    else kronFin (B 8) (M ⟨i.1 - 8, by omega⟩)
  refine ⟨M', fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i.1 < 8
    · simp only [M', hi, ↓reduceDIte, kronFin_transpose, hB.1, Matrix.transpose_one]
    · simp only [M', hi, ↓reduceDIte, kronFin_transpose, hB.1, hM.1]
  · by_cases hi : i.1 < 8
    · by_cases hj : j.1 < 8
      · set a : Fin 9 := ⟨i.1, by omega⟩
        set b : Fin 9 := ⟨j.1, by omega⟩
        have hab : a = b ↔ i = j := by simp [a, b, Fin.ext_iff]
        simp only [M', hi, hj, ↓reduceDIte, kronFin_mul, mul_one, ← kronFin_add_left]
        change kronFin (B a * B b + B b * B a) 1 = if i = j then (2 : ℝ) • 1 else 0
        rw [hB.2.1 a b]
        by_cases hij : i = j
        · have hab' : a = b := hab.mpr hij
          simp only [hij, hab', ↓reduceIte, kronFin_smul_left, kronFin_one]
        · have hab' : a ≠ b := mt hab.mp hij
          simp only [hij, hab', ↓reduceIte, kronFin_zero_left]
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        have ha8 : (⟨i.1, by omega⟩ : Fin 9) ≠ 8 := by simp [Fin.ext_iff]; omega
        simp only [M', hi, hj, hij, ↓reduceDIte, ↓reduceIte, kronFin_mul, one_mul, mul_one,
          ← kronFin_add_left]
        rw [show B ⟨i.1, by omega⟩ * B 8 + B 8 * B ⟨i.1, by omega⟩ = 0 by
          simpa [ha8] using hB.2.1 ⟨i.1, by omega⟩ 8, kronFin_zero_left]
    · by_cases hj : j.1 < 8
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        have hb8 : (8 : Fin 9) ≠ ⟨j.1, by omega⟩ := by simp [Fin.ext_iff]; omega
        simp only [M', hi, hj, hij, ↓reduceDIte, ↓reduceIte, kronFin_mul, one_mul, mul_one,
          ← kronFin_add_left]
        rw [show B 8 * B ⟨j.1, by omega⟩ + B ⟨j.1, by omega⟩ * B 8 = 0 by
          simpa [hb8] using hB.2.1 8 ⟨j.1, by omega⟩, kronFin_zero_left]
      · set a : Fin q := ⟨i.1 - 8, by omega⟩
        set b : Fin q := ⟨j.1 - 8, by omega⟩
        have hab : a = b ↔ i = j := by simp [a, b, Fin.ext_iff]; omega
        simp only [M', hi, hj, ↓reduceDIte, kronFin_mul, hB_sq, ← kronFin_add_right]
        change kronFin 1 (M a * M b + M b * M a) = if i = j then (2 : ℝ) • 1 else 0
        rw [hM.2.1 a b]
        by_cases hij : i = j
        · have hab' : a = b := hab.mpr hij
          simp only [hij, hab', ↓reduceIte, kronFin_smul_right, kronFin_one]
        · have hab' : a ≠ b := mt hab.mp hij
          simp only [hij, hab', ↓reduceIte, kronFin_zero_right]
  · by_cases hi : i.1 < 8 <;> simp [M', hi, kronFin_trace, hB.2.2]

private lemma symmCliffordMat_two_pow (v : ℕ) :
    ∃ M : Fin (TauCeti.radonHurwitzOfVal v + 1) → Matrix (Fin (2 * 2 ^ v)) (Fin (2 * 2 ^ v)) ℝ,
      IsSymmCliffordMat (2 * 2 ^ v) (TauCeti.radonHurwitzOfVal v + 1) M := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hv : v < 4
    · have hrh : TauCeti.radonHurwitzOfVal v = 2 ^ v :=
        (TauCeti.radonHurwitzOfVal_eq_two_pow_iff v).mpr (by omega)
      rw [hrh]
      exact symmCliffordMat_base v hv
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + 4 := ⟨v - 4, by omega⟩
      rw [TauCeti.radonHurwitzOfVal_add_four, show TauCeti.radonHurwitzOfVal u + 8 + 1 =
        (TauCeti.radonHurwitzOfVal u + 1) + 8 by omega]
      obtain ⟨M, hM⟩ := ih u (by omega)
      obtain ⟨M', hM'⟩ := symmCliffordMat_step_sixteen hM
      exact isSymmCliffordMat_reindex (by ring) hM'

private lemma symmCliffordMat_mul_right {d q : ℕ} (k : ℕ)
    {M : Fin q → Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmCliffordMat d q M) :
    ∃ M' : Fin q → Matrix (Fin (d * k)) (Fin (d * k)) ℝ,
      IsSymmCliffordMat (d * k) q M' := by
  refine ⟨fun i ↦ kronFin (M i) 1, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [kronFin_transpose, hM.1, Matrix.transpose_one]
  · rw [kronFin_mul, kronFin_mul, mul_one, ← kronFin_add_left, hM.2.1 i j]
    by_cases hij : i = j <;> simp [hij, kronFin_smul_left, kronFin_one, kronFin_zero_left]
  · rw [kronFin_trace, hM.2.2, zero_mul]

/-- **Radon--Hurwitz existence theorem for symmetric Clifford systems**: for any $p > 0$ and
$q \ge 0$ with $q - 1 \le \rho(p)$, $\mathbb{R}^{2p}$ carries an explicit traceless symmetric
Clifford system of size $q$. -/
theorem exists_symmetricCliffordSystem_of_le_radonHurwitz
    {p q : ℕ} (hp : 0 < p) (hle : q - 1 ≤ TauCeti.radonHurwitz p) :
    ∃ P : Fin q → Module.End ℝ (EuclideanSpace ℝ (Fin (2 * p))),
      IsSymmetricCliffordSystem (innerBilin (EuclideanSpace ℝ (Fin (2 * p)))) P ∧
        ∀ i : Fin q, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * p))) (P i) = 0 := by
  set v := padicValNat 2 p with hv_def
  have hdvd : 2 ^ v ∣ p := by
    rw [hv_def, show padicValNat 2 p = multiplicity 2 p from Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 p
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨M₀, hM₀⟩ := symmCliffordMat_two_pow v
  obtain ⟨M₁, hM₁⟩ := symmCliffordMat_mul_right k hM₀
  obtain ⟨M₂, hM₂⟩ := isSymmCliffordMat_reindex
    (show 2 * 2 ^ v * k = 2 * p by rw [mul_assoc, ← hk]) hM₁
  have hq_le : q ≤ TauCeti.radonHurwitzOfVal v + 1 := by
    rw [TauCeti.radonHurwitz_of_ne_zero hp.ne', ← hv_def] at hle
    omega
  let M : Fin q → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := fun i ↦ M₂ (Fin.castLE hq_le i)
  let b := (EuclideanSpace.basisFun (Fin (2 * p)) ℝ).toBasis
  refine ⟨fun i ↦ Matrix.toLin b b (M i), ⟨fun i x y ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [innerBilin_apply, b, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hsym : M i s r = M i r s := by
      have ht := congr_fun (congr_fun (hM₂.1 (Fin.castLE hq_le i)) r) s
      simpa [M] using ht
    rw [hsym]
    ring
  · rw [← Matrix.toLin_mul b b b, ← Matrix.toLin_mul b b b, ← map_add]
    have hMij : M i * M j + M j * M i = if i = j then (2 : ℝ) • 1 else 0 := by
      have h := hM₂.2.1 (Fin.castLE hq_le i) (Fin.castLE hq_le j)
      have heq : (Fin.castLE hq_le i = Fin.castLE hq_le j) ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [M, heq] using h
    rw [hMij]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, map_smul, Matrix.toLin_one]
    · simp only [hij, ↓reduceIte, map_zero]
  · rw [Matrix.trace_toLin_eq]
    exact hM₂.2.2 (Fin.castLE hq_le i)

/-- **Radon--Hurwitz equivalence for symmetric Clifford systems**: for $p > 0$ and $q > 0$,
$\mathbb{R}^{2p}$ carries a symmetric Clifford system of size $q$ if and only if
$q - 1 \le \rho(p)$. -/
theorem exists_isSymmetricCliffordSystem_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (∃ P : Fin q → Module.End ℝ (EuclideanSpace ℝ (Fin (2 * p))),
      IsSymmetricCliffordSystem (innerBilin (EuclideanSpace ℝ (Fin (2 * p)))) P) ↔
      q - 1 ≤ TauCeti.radonHurwitz p := by
  refine ⟨fun ⟨P, hP⟩ ↦ symmetricCliffordSystem_card_sub_one_le_radonHurwitz hp hq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * p)) hP,
    fun hle ↦ let ⟨P, hP, _⟩ := exists_symmetricCliffordSystem_of_le_radonHurwitz hp hle
      ⟨P, hP⟩⟩

end Existence

end SymmetricCliffordSystem

end HsiangAlgebra
