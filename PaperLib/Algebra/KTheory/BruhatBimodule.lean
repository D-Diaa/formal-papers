module

public import PaperLib.Algebra.KTheory.BruhatMonomial
public import PaperLib.Algebra.KTheory.SteinbergSymbol

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Left and Right Bruhat Operators and Borelian Commutativity

Building on `PaperLib.Algebra.KTheory.KubotaCocycle` and
`PaperLib.Algebra.KTheory.BruhatMonomial`, this module constructs Matsumoto's left and right
Bruhat permutation operators on `GL (Fin m) F × A` (Matsumoto 1969 and Milnor 1971, Section 12),
proves transitivity of `bruhatRightSubgroup` from `(1, 1)`, establishes the left and right Tits
coordinate transition formulas and unipotent peeling identities, and proves pairwise commutativity
between all left generators and Borelian right generators (`R_u`, `R_{d'}`, and `L_u` vs. `R_k`).

## Main declarations

* `Algebra.KTheory.bruhatLeftUpper`, `Algebra.KTheory.bruhatLeftWeylFactor`,
  `Algebra.KTheory.bruhatLeftWeyl`, `Algebra.KTheory.bruhatRightUpper`,
  `Algebra.KTheory.bruhatRightDiag`, `Algebra.KTheory.bruhatRightWeylFactor`,
  `Algebra.KTheory.bruhatRightWeyl`, `Algebra.KTheory.bruhatRightCentral`: left and right Bruhat
  permutations on `GL (Fin m) F × A`.
* `Algebra.KTheory.bruhatRightSubgroup`, `Algebra.KTheory.exists_bruhatRight_eq`,
  `Algebra.KTheory.bruhatLeftWeyl_comp_leftUpper_of_zero`,
  `Algebra.KTheory.bruhatRightWeyl_comp_rightUpper_of_zero`,
  `Algebra.KTheory.bruhatRightWeyl_comp_rightDiag`,
  `Algebra.KTheory.bruhatLeftUpper_comm_rightUpper`,
  `Algebra.KTheory.bruhatLeftUpper_comm_rightDiag`,
  `Algebra.KTheory.bruhatLeftUpper_comm_rightWeyl`,
  `Algebra.KTheory.bruhatLeftWeyl_comm_rightUpper`,
  `Algebra.KTheory.bruhatLeftWeyl_comm_rightDiag`: right transitivity, unipotent Weyl peeling,
  right Weyl-diagonal conjugation, and Borelian left-right commutativity.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace PaperLib.Algebra.KTheory

/-! ## Left and right Bruhat permutation operators -/

section BruhatBimodule

variable {F A : Type*} [Field F] [CommGroup A]

/-- Left unipotent permutation `L_u (M, z) = (u * M, z)` on `GL (Fin m) F × A`. -/
@[expose]
def bruhatLeftUpper {m : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := ((u : Matrix.GeneralLinearGroup (Fin m) F) * p.1, p.2)
  invFun p := ((u : Matrix.GeneralLinearGroup (Fin m) F)⁻¹ * p.1, p.2)
  left_inv p := by simp [inv_mul_cancel_left]
  right_inv p := by simp [mul_inv_cancel_left]

omit [CommGroup A] in
/-- Evaluation formula for `bruhatLeftUpper`. -/
@[simp]
theorem bruhatLeftUpper_apply {m : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin m) F)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatLeftUpper (A := A) u p = ((u : Matrix.GeneralLinearGroup (Fin m) F) * p.1, p.2) := rfl

/-- Central cocycle factor in `A` for the left adjacent Weyl permutation `L_l`. -/
def bruhatLeftWeylFactor (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F) : A := by
  classical
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  let s_l : Equiv.Perm (Fin m) := Equiv.swap l₀ l'
  let w := bruhatPerm M
  let d := bruhatDiag M
  let r : F := ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) l₀ l'
  exact if hr : r = 0 then
    if w.symm l₀ < w.symm l' then 1
    else
      let u := pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)
      weylTorusCocycle s m (s_l * w) u * torusCocycle s m (u ∘ ⇑(s_l * w)) d
  else
    let ur := Units.mk0 r hr
    let u := pairUnits l₀ l' (-ur⁻¹) (-ur)
    weylTorusCocycle s m w u * torusCocycle s m (u ∘ ⇑w) d

/-- Explicit `let`-free unfolding of `bruhatLeftWeylFactor` at named adjacent indices `l₀, l'`. -/
theorem bruhatLeftWeylFactor_eq (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F)
    (l₀ l' : Fin m) (hl₀ : l₀ = ⟨l, by omega⟩) (hl' : l' = ⟨l + 1, hl⟩) :
    bruhatLeftWeylFactor s l hl M = by
      classical
      exact if hr : ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' = 0 then
        if (bruhatPerm M).symm l₀ < (bruhatPerm M).symm l' then 1
        else
          weylTorusCocycle s m (Equiv.swap l₀ l' * bruhatPerm M)
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)) *
          torusCocycle s m
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(Equiv.swap l₀ l' * bruhatPerm M))
            (bruhatDiag M)
      else
        weylTorusCocycle s m (bruhatPerm M)
          (pairUnits l₀ l' (-(Units.mk0 _ hr)⁻¹) (-Units.mk0 _ hr)) *
        torusCocycle s m
          (pairUnits l₀ l' (-(Units.mk0 _ hr)⁻¹) (-Units.mk0 _ hr) ∘ ⇑(bruhatPerm M))
          (bruhatDiag M) := by
  subst hl₀
  subst hl'
  rfl

/-- Left adjacent Weyl permutation `L_l` on `GL (Fin m) F × A` for `l + 1 < m`. -/
@[expose]
def bruhatLeftWeyl (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩) * p.1,
    p.2 * bruhatLeftWeylFactor s l hl p.1)
  invFun p :=
    let g := (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩))⁻¹ * p.1
    (g, p.2 * (bruhatLeftWeylFactor s l hl g)⁻¹)
  left_inv p := by simp [inv_mul_cancel_left]
  right_inv p := by simp [mul_inv_cancel_left]

/-- Evaluation formula for `bruhatLeftWeyl`. -/
@[simp]
theorem bruhatLeftWeyl_apply (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatLeftWeyl s l hl p =
      (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩) * p.1,
        p.2 * bruhatLeftWeylFactor s l hl p.1) := rfl

/-- Right unipotent permutation `R_u (M, z) = (M * u, z)` on `GL (Fin m) F × A`. -/
@[expose]
def bruhatRightUpper {m : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := (p.1 * (u : Matrix.GeneralLinearGroup (Fin m) F), p.2)
  invFun p := (p.1 * (u : Matrix.GeneralLinearGroup (Fin m) F)⁻¹, p.2)
  left_inv p := by simp [mul_inv_cancel_right]
  right_inv p := by simp [inv_mul_cancel_right]

omit [CommGroup A] in
/-- Evaluation formula for `bruhatRightUpper`. -/
@[simp]
theorem bruhatRightUpper_apply {m : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin m) F)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatRightUpper (A := A) u p = (p.1 * (u : Matrix.GeneralLinearGroup (Fin m) F), p.2) := rfl

/-- Right diagonal torus permutation `R_{d'} (M, z) = (M * diagGL d', z * torusCocycle d d')`. -/
@[expose]
def bruhatRightDiag (s : Fˣ → Fˣ → A) {m : ℕ} (d' : Fin m → Fˣ) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := (p.1 * TauCeti.diagGL d', p.2 * torusCocycle s m (bruhatDiag p.1) d')
  invFun p :=
    let g := p.1 * (TauCeti.diagGL d')⁻¹
    (g, p.2 * (torusCocycle s m (bruhatDiag g) d')⁻¹)
  left_inv p := by simp [mul_inv_cancel_right]
  right_inv p := by simp [inv_mul_cancel_right]

/-- Evaluation formula for `bruhatRightDiag`. -/
@[simp]
theorem bruhatRightDiag_apply (s : Fˣ → Fˣ → A) {m : ℕ} (d' : Fin m → Fˣ)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatRightDiag s d' p =
      (p.1 * TauCeti.diagGL d', p.2 * torusCocycle s m (bruhatDiag p.1) d') := rfl

/-- Central cocycle factor in `A` for the right adjacent Weyl permutation `R_k`. -/
def bruhatRightWeylFactor (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F) : A := by
  classical
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  let s_k : Equiv.Perm (Fin m) := Equiv.swap k₀ k'
  let w := bruhatPerm M
  let d := bruhatDiag M
  let q : F := ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) k₀ k'
  exact if w k₀ < w k' then
    s (d k') (-d k₀)
  else if hq : q = 0 then
    s (d k') (-d k₀) * torusCocycle s m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) (d ∘ ⇑s_k)
  else
    let qp := Units.mk0 q hq * d k₀ * (d k')⁻¹
    s (d k') (-d k₀) * torusCocycle s m (pairUnits k₀ k' (-qp) (-qp⁻¹)) (d ∘ ⇑s_k)

/-- Explicit `let`-free unfolding of `bruhatRightWeylFactor` at named adjacent indices `k₀, k'`. -/
theorem bruhatRightWeylFactor_eq (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F)
    (k₀ k' : Fin m) (hk₀ : k₀ = ⟨k, by omega⟩) (hk' : k' = ⟨k + 1, hk⟩) :
    bruhatRightWeylFactor s k hk M = by
      classical
      exact if bruhatPerm M k₀ < bruhatPerm M k' then
        s (bruhatDiag M k') (-bruhatDiag M k₀)
      else if hq : ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) k₀ k' = 0 then
        s (bruhatDiag M k') (-bruhatDiag M k₀) *
          torusCocycle s m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ))
            (bruhatDiag M ∘ ⇑(Equiv.swap k₀ k'))
      else
        let qp := Units.mk0 _ hq * bruhatDiag M k₀ * (bruhatDiag M k')⁻¹
        s (bruhatDiag M k') (-bruhatDiag M k₀) *
          torusCocycle s m (pairUnits k₀ k' (-qp) (-qp⁻¹))
            (bruhatDiag M ∘ ⇑(Equiv.swap k₀ k')) := by
  subst hk₀
  subst hk'
  rfl

/-- Right adjacent Weyl permutation `R_k` on `GL (Fin m) F × A` for `k + 1 < m`. -/
@[expose]
def bruhatRightWeyl (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ) (hk : k + 1 < m) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := (p.1 * titsWeyl F m (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩),
    p.2 * bruhatRightWeylFactor s k hk p.1)
  invFun p :=
    let g := p.1 * (titsWeyl F m (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))⁻¹
    (g, p.2 * (bruhatRightWeylFactor s k hk g)⁻¹)
  left_inv p := by simp [mul_inv_cancel_right]
  right_inv p := by simp [inv_mul_cancel_right]

/-- Evaluation formula for `bruhatRightWeyl`. -/
@[simp]
theorem bruhatRightWeyl_apply (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatRightWeyl s k hk p =
      (p.1 * titsWeyl F m (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩),
        p.2 * bruhatRightWeylFactor s k hk p.1) := rfl

/-- Right central translation `R_c (M, z) = (M, z * c)` on `GL (Fin m) F × A`. -/
@[expose]
def bruhatRightCentral {m : ℕ} (c : A) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) where
  toFun p := (p.1, p.2 * c)
  invFun p := (p.1, p.2 * c⁻¹)
  left_inv p := by simp [mul_inv_cancel_right]
  right_inv p := by simp [inv_mul_cancel_right]

/-- Evaluation formula for `bruhatRightCentral`. -/
@[simp]
theorem bruhatRightCentral_apply {m : ℕ} (c : A)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatRightCentral (F := F) (m := m) c p = (p.1, p.2 * c) := rfl

/-- Subgroup of `Perm (GL (Fin m) F × A)` generated by all right Bruhat operators. -/
@[expose]
def bruhatRightSubgroup (s : Fˣ → Fˣ → A) (m : ℕ) :
    Subgroup (Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A)) :=
  Subgroup.closure
    ((Set.range fun u : TauCeti.upperUnitriangularGroup (Fin m) F ↦ bruhatRightUpper (A := A) u) ∪
      (Set.range fun d' : Fin m → Fˣ ↦ bruhatRightDiag s d') ∪
      {π | ∃ (k : ℕ) (hk : k + 1 < m), bruhatRightWeyl s k hk = π} ∪
      (Set.range fun c : A ↦ bruhatRightCentral (F := F) (m := m) c))

/-- **Right-Operator Transitivity**: every `(M, z) ∈ GL (Fin m) F × A` is reached from `(1, 1)` by
an element of `bruhatRightSubgroup s m`. -/
theorem exists_bruhatRight_eq (s : Fˣ → Fˣ → A) {m : ℕ}
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    ∃ ρ ∈ bruhatRightSubgroup s m, ρ (1, 1) = p := by
  let K : Subgroup (Matrix.GeneralLinearGroup (Fin m) F) :=
    { carrier := {g | ∃ ρ ∈ bruhatRightSubgroup s m, ∀ q, (ρ q).1 = q.1 * g}
      one_mem' := ⟨1, one_mem _, fun q ↦ by simp⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨ρ₁, hρ₁, h₁⟩ ⟨ρ₂, hρ₂, h₂⟩
        refine ⟨ρ₂ * ρ₁, mul_mem hρ₂ hρ₁, fun q ↦ ?_⟩
        rw [Equiv.Perm.coe_mul, Function.comp_apply, h₂, h₁, mul_assoc]
      inv_mem' := by
        rintro g ⟨ρ, hρ, h⟩
        refine ⟨ρ⁻¹, inv_mem hρ, fun q ↦ ?_⟩
        have hq := h (ρ⁻¹ q)
        have happ : ρ (ρ⁻¹ q) = q := by
          change (ρ * ρ⁻¹) q = q
          rw [mul_inv_cancel, Equiv.Perm.one_apply]
        rw [happ] at hq
        exact eq_mul_inv_of_mul_eq hq.symm }
  have hU_le : ∀ u : TauCeti.upperUnitriangularGroup (Fin m) F,
      (u : Matrix.GeneralLinearGroup (Fin m) F) ∈ K := fun u ↦
    ⟨bruhatRightUpper u, Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))),
      fun _ ↦ rfl⟩
  have hD_le : ∀ d' : Fin m → Fˣ, TauCeti.diagGL d' ∈ K := fun d' ↦
    ⟨bruhatRightDiag s d', Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨d', rfl⟩))),
      fun _ ↦ rfl⟩
  have hB_le : TauCeti.upperTriangularGroup (Fin m) F ≤ K := by
    intro b hb
    let d := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩
    have hdB : (TauCeti.diagGL d)⁻¹ ∈ TauCeti.upperTriangularGroup (Fin m) F :=
      (TauCeti.upperTriangularGroup (Fin m) F).inv_mem
        (TauCeti.UpperTriangularGroup.diagonalTorus_le
          (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
    let u : Matrix.GeneralLinearGroup (Fin m) F := (TauCeti.diagGL d)⁻¹ * b
    have hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) F := by
      rw [← TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := ⟨u, mul_mem hdB hb⟩)]
      have hsub : (⟨u, mul_mem hdB hb⟩ : TauCeti.upperTriangularGroup (Fin m) F) =
          (TauCeti.UpperTriangularGroup.diagonalHom d)⁻¹ * ⟨b, hb⟩ := Subtype.ext (by simp [u])
      rw [hsub, map_mul, map_inv, TauCeti.UpperTriangularGroup.diag_diagonalHom, inv_mul_cancel]
    have hb_eq : b = TauCeti.diagGL d * u := by simp [u]
    rw [hb_eq]
    exact K.mul_mem (hD_le d) (hU_le ⟨u, hu⟩)
  have hP_le : ∀ w : Equiv.Perm (Fin m), TauCeti.permutationGL (k := F) w ∈ K := by
    intro w
    obtain _ | n := m
    · rw [Subsingleton.elim w 1, map_one]
      exact K.one_mem
    · have hw : w ∈ Submonoid.closure
          (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top w
      induction hw using Submonoid.closure_induction with
      | mem _ hx =>
          obtain ⟨i, rfl⟩ := hx
          let s_i := Equiv.swap i.castSucc i.succ
          have hW : titsWeyl F (n + 1) s_i ∈ K :=
            ⟨bruhatRightWeyl s i.val (Nat.succ_lt_succ i.isLt),
              Subgroup.subset_closure (Or.inl (Or.inr ⟨i.val, Nat.succ_lt_succ i.isLt, rfl⟩)),
              fun _ ↦ rfl⟩
          have hp_eq : TauCeti.permutationGL (k := F) s_i =
              titsWeyl F (n + 1) s_i * (TauCeti.diagGL (titsSign F (n + 1) s_i))⁻¹ := by
            simp [titsWeyl_def]
          rw [hp_eq]
          exact K.mul_mem hW (K.inv_mem (hD_le _))
      | one =>
          rw [map_one]
          exact K.one_mem
      | mul _ _ _ _ ih₁ ih₂ =>
          rw [map_mul]
          exact K.mul_mem ih₁ ih₂
  have hK_top : K = ⊤ := top_unique <|
    (TauCeti.closure_upperTriangularGroup_union_range_permutationGL F m).ge.trans <|
      (Subgroup.closure_le K).mpr <| Set.union_subset hB_le <| Set.range_subset_iff.mpr hP_le
  obtain ⟨ρ₀, hρ₀, hproj⟩ := (hK_top ▸ Subgroup.mem_top p.1 : p.1 ∈ K)
  let z₀ := (ρ₀ (1, 1)).2
  have hc_mem : bruhatRightCentral (F := F) (m := m) (z₀⁻¹ * p.2) ∈ bruhatRightSubgroup s m :=
    Subgroup.subset_closure (Or.inr ⟨z₀⁻¹ * p.2, rfl⟩)
  refine ⟨bruhatRightCentral (z₀⁻¹ * p.2) * ρ₀, mul_mem hc_mem hρ₀, ?_⟩
  rw [Equiv.Perm.coe_mul, Function.comp_apply, bruhatRightCentral_apply]
  refine Prod.ext (by rw [hproj (1, 1), one_mul]) ?_
  change z₀ * (z₀⁻¹ * p.2) = p.2
  rw [mul_inv_cancel_left]

omit [CommGroup A] in
/-- Elementary transvections `e_{ij}(c)` with `i < j` belong to `upperUnitriangularGroup`. -/
theorem transvectionUnit_mem_upperUnitriangular {m : ℕ} {i j : Fin m} (hij : i < j)
    (c : F) : TauCeti.transvectionUnit hij.ne c ∈ TauCeti.upperUnitriangularGroup (Fin m) F := by
  have hentry : ∀ a b : Fin m,
      ((TauCeti.transvectionUnit hij.ne c : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) a b =
        (if a = b then 1 else 0) + (if i = a ∧ j = b then c else 0) := fun a b ↦ by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun a b hba ↦ (hentry a b).trans ?_, fun a ↦ (hentry a a).trans ?_⟩
  · have hab : a ≠ b := (Fin.lt_def.mpr (Fin.lt_def.mp hba)).ne'
    have hij_ab : ¬(i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ by
      rw [← ha, ← hb] at hba
      exact hij.not_gt (Fin.lt_def.mpr (Fin.lt_def.mp hba))
    simp [hab, hij_ab]
  · have hij_aa : ¬(i = a ∧ j = a) := fun ⟨ha, hb⟩ ↦ hij.ne (ha.trans hb.symm)
    simp [hij_aa]

private lemma conj_inv_diagGL_entry {m : ℕ} (d' : Fin m → Fˣ)
    (M : Matrix.GeneralLinearGroup (Fin m) F) (a b : Fin m) :
    (((TauCeti.diagGL d')⁻¹ * M * TauCeti.diagGL d' : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) a b =
      (((d' a)⁻¹ : Fˣ) : F) * (M : Matrix (Fin m) (Fin m) F) a b * (d' b : F) := by
  rw [← map_inv TauCeti.diagGL d', Units.val_mul, Units.val_mul, TauCeti.diagGL_coe,
    TauCeti.diagGL_coe, Matrix.mul_apply, Finset.sum_eq_single b, Matrix.mul_apply,
    Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    rw [Matrix.diagonal_apply_ne _ hxa.symm, zero_mul]
  · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
  · intro x _ hxb
    rw [Matrix.diagonal_apply_ne _ hxb, mul_zero]
  · exact fun hb ↦ False.elim (hb (Finset.mem_univ b))

private lemma conj_inv_diagGL_mem_upperUnitriangular {m : ℕ} (d' : Fin m → Fˣ)
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    (TauCeti.diagGL d')⁻¹ * (u : Matrix.GeneralLinearGroup (Fin m) F) * TauCeti.diagGL d' ∈
      TauCeti.upperUnitriangularGroup (Fin m) F := by
  have huU := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ (conj_inv_diagGL_entry d' u i j).trans ?_,
    fun i ↦ (conj_inv_diagGL_entry d' u i i).trans ?_⟩
  · rw [huU.isUpperTriangular hji, mul_zero, zero_mul]
  · rw [huU.apply_diag i, mul_one, Units.inv_mul]

/-- Right evaluation of `torusCocycle` against a rank-one coroot vector `pairUnits k₀ k' x₀ x₀⁻¹`.
-/
theorem torusCocycle_pairUnits_right {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {k₀ k' : Fin m} (hkk' : k₀.val + 1 = k'.val) (x₀ : Fˣ) (y : Fin m → Fˣ) :
    torusCocycle s m y (pairUnits k₀ k' x₀ x₀⁻¹) = s (y k') x₀⁻¹ := by
  have hklt : k₀ < k' := Fin.lt_def.mpr (by omega)
  have hkne : k₀ ≠ k' := hklt.ne
  let x := pairUnits k₀ k' x₀ x₀⁻¹
  rw [torusCocycle_def, Finset.prod_filter, Fintype.prod_prod_type]
  have hrow : ∀ i : Fin m, i ≠ k' →
      (∏ j : Fin m, if i ≤ j then s (y i) (x j) else 1) = 1 := by
    intro i hik'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ k'⟩)]
    have hrest : ∏ j ∈ (Finset.univ.erase k₀).erase k',
        (if i ≤ j then s (y i) (x j) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hxj : x j = 1 := by simp [x, pairUnits_def, hj.1, hj.2]
      rw [hxj, hs.map_one_right, ite_self]
    rw [hrest, mul_one]
    by_cases hik₀ : i ≤ k₀
    · have hik'_le : i ≤ k' := hik₀.trans hklt.le
      simp only [hik₀, hik'_le, ↓reduceIte, x, pairUnits_def, hkne.symm]
      rw [← hs.map_mul_right, mul_inv_cancel, hs.map_one_right]
    · have hk'_lt : k' < i := by
        have h1 := Fin.lt_def.mp (lt_of_not_ge hik₀)
        have h2 : i.val ≠ k'.val := Fin.val_ne_of_ne hik'
        exact Fin.lt_def.mpr (by omega)
      simp [hik₀, hk'_lt.not_ge]
  rw [Finset.prod_eq_single k' (fun i _ hi ↦ hrow i hi)
    (fun h ↦ False.elim (h (Finset.mem_univ k')))]
  rw [Finset.prod_eq_single k']
  · simp [x, pairUnits_def, hkne.symm]
  · intro j _ hjk'
    by_cases hle : k' ≤ j
    · have hjk₀ : j ≠ k₀ := fun h ↦ by
        rw [h] at hle
        exact hklt.not_ge hle
      have hxj : x j = 1 := by simp [x, pairUnits_def, hjk₀, hjk']
      rw [hxj, hs.map_one_right, ite_self]
    · simp [hle]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k'))

/-- Left evaluation of `torusCocycle` against a rank-one coroot vector `pairUnits k₀ k' x₀ x₀⁻¹`. -/
theorem torusCocycle_pairUnits_left {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {k₀ k' : Fin m} (hkk' : k₀.val + 1 = k'.val) (x₀ : Fˣ) (y : Fin m → Fˣ) :
    torusCocycle s m (pairUnits k₀ k' x₀ x₀⁻¹) y = s x₀ (y k₀) := by
  have hklt : k₀ < k' := Fin.lt_def.mpr (by omega)
  have hkne : k₀ ≠ k' := hklt.ne
  let x := pairUnits k₀ k' x₀ x₀⁻¹
  rw [torusCocycle_def, Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_comm]
  have hcol : ∀ j : Fin m, j ≠ k₀ →
      (∏ i : Fin m, if i ≤ j then s (x i) (y j) else 1) = 1 := by
    intro j hjk₀
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ k'⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase k₀).erase k',
        (if i ≤ j then s (x i) (y j) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hxi : x i = 1 := by simp [x, pairUnits_def, hi.1, hi.2]
      rw [hxi, hs.map_one_left, ite_self]
    rw [hrest, mul_one]
    by_cases hk'j : k' ≤ j
    · have hk₀j : k₀ ≤ j := hklt.le.trans hk'j
      simp only [hk₀j, hk'j, ↓reduceIte, x, pairUnits_def, hkne.symm]
      rw [← hs.map_mul_left, mul_inv_cancel, hs.map_one_left]
    · have hjk₀_lt : j < k₀ := by
        have h1 := Fin.lt_def.mp (lt_of_not_ge hk'j)
        have h2 : j.val ≠ k₀.val := Fin.val_ne_of_ne hjk₀
        exact Fin.lt_def.mpr (by omega)
      simp [hjk₀_lt.not_ge, hk'j]
  rw [Finset.prod_eq_single k₀ (fun j _ hj ↦ hcol j hj)
    (fun h ↦ False.elim (h (Finset.mem_univ k₀)))]
  rw [Finset.prod_eq_single k₀]
  · simp [x, pairUnits_def]
  · intro i _ hik₀
    by_cases hle : i ≤ k₀
    · have hik' : i ≠ k' := fun h ↦ by
        rw [h] at hle
        exact hklt.not_ge hle
      have hxi : x i = 1 := by simp [x, pairUnits_def, hik₀, hik']
      rw [hxi, hs.map_one_left, ite_self]
    · simp [hle]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))

/-- Negated-inverse Steinberg identities `s (-x) x⁻¹ = s x (-x⁻¹) = s (-x⁻¹) x = s x⁻¹ (-x) = 1`.
-/
theorem steinberg_neg_inv {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (x : Fˣ) :
    s (-x) x⁻¹ = 1 ∧ s x (-x⁻¹) = 1 ∧ s (-x⁻¹) x = 1 ∧ s x⁻¹ (-x) = 1 := by
  have h1 : s x (-x⁻¹) = 1 := by
    rw [show (-x⁻¹ : Fˣ) = (-1 : Fˣ) * x⁻¹ from Units.ext (by simp), hs.map_mul_right,
      hs.map_inv_right, hs.map_self_eq_neg_one, mul_inv_cancel]
  have h2 : s (-x) x⁻¹ = 1 := by
    have h1' : s x⁻¹ (-((x⁻¹)⁻¹)) = 1 := by
      rw [show (-((x⁻¹)⁻¹) : Fˣ) = (-1 : Fˣ) * (x⁻¹)⁻¹ from Units.ext (by simp),
        hs.map_mul_right, hs.map_inv_right, hs.map_self_eq_neg_one, mul_inv_cancel]
    rw [hs.symm x⁻¹ (-x), show (-x : Fˣ) = -((x⁻¹)⁻¹) from Units.ext (by simp), h1', inv_one]
  refine ⟨h2, h1, ?_, ?_⟩
  · rw [hs.symm x (-x⁻¹), h1, inv_one]
  · rw [hs.symm (-x) x⁻¹, h2, inv_one]

/-- When `bruhatDiag M = 1`, the right Weyl cocycle factor `bruhatRightWeylFactor` vanishes. -/
theorem bruhatRightWeylFactor_of_diag_one {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (k : ℕ) (hk : k + 1 < m) {M : Matrix.GeneralLinearGroup (Fin m) F}
    (hd : bruhatDiag M = 1) : bruhatRightWeylFactor s k hk M = 1 := by
  classical
  have hd_comp : ((1 : Fin m → Fˣ) ∘ ⇑(Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩)) = 1 := by
    rfl
  rw [bruhatRightWeylFactor]
  simp only [hd, Pi.one_apply, hs.map_one_left, one_mul, hd_comp, torusCocycle_one_right hs,
    ite_self, dite_eq_ite]

/-- Congruence of `bruhatLeftWeylFactor` with respect to `(w, d, j_{l, l+1})`. -/
theorem bruhatLeftWeylFactor_congr (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    {M₁ M₂ : Matrix.GeneralLinearGroup (Fin m) F}
    (hw : bruhatPerm M₁ = bruhatPerm M₂) (hd : bruhatDiag M₁ = bruhatDiag M₂)
    (hr : ((bruhatLeftUnip M₁ : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩ =
      ((bruhatLeftUnip M₂ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩) :
    bruhatLeftWeylFactor s l hl M₁ = bruhatLeftWeylFactor s l hl M₂ := by
  classical
  by_cases hr₁ : ((bruhatLeftUnip M₁ : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩ = 0
  · have hr₂ := hr.symm.trans hr₁
    simp [bruhatLeftWeylFactor, hw, hd, hr₁, hr₂]
  · have hr₂ : ((bruhatLeftUnip M₂ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩ ≠ 0 := hr ▸ hr₁
    have hu : Units.mk0 _ hr₁ = Units.mk0 _ hr₂ := Units.ext hr
    simp only [bruhatLeftWeylFactor, hr₁, hr₂, ↓reduceDIte, hw, hd, hu]

/-- Congruence of `bruhatRightWeylFactor` with respect to `(w, d)` and `u_{k, k+1}` when
`¬(w k < w (k + 1))`. -/
theorem bruhatRightWeylFactor_congr (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    {M₁ M₂ : Matrix.GeneralLinearGroup (Fin m) F}
    (hw : bruhatPerm M₁ = bruhatPerm M₂) (hd : bruhatDiag M₁ = bruhatDiag M₂)
    (hq : ¬(bruhatPerm M₂ ⟨k, by omega⟩ < bruhatPerm M₂ ⟨k + 1, hk⟩) →
      ((bruhatRightUnip M₁ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) ⟨k, by omega⟩ ⟨k + 1, hk⟩ =
      ((bruhatRightUnip M₂ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    bruhatRightWeylFactor s k hk M₁ = bruhatRightWeylFactor s k hk M₂ := by
  classical
  rw [bruhatRightWeylFactor, bruhatRightWeylFactor]
  simp only [hw, hd]
  split_ifs with hlt hq₁ hq₂ hq₂
  · rfl
  · rfl
  · exact False.elim (hq₂ (hq hlt ▸ hq₁))
  · exact False.elim (hq₁ ((hq hlt).symm ▸ hq₂))
  · have hu : Units.mk0 _ hq₁ = Units.mk0 _ hq₂ := Units.ext (hq hlt)
    rw [hu]

variable [Nontrivial Fˣ]

private lemma bruhatCoords_mul_rightUpper {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) F)
    (u' : TauCeti.upperUnitriangularGroup (Fin m) F) :
    bruhatPerm (M * (u' : Matrix.GeneralLinearGroup (Fin m) F)) = bruhatPerm M ∧
      bruhatDiag (M * (u' : Matrix.GeneralLinearGroup (Fin m) F)) = bruhatDiag M ∧
      (bruhatLeftUnip (M * (u' : Matrix.GeneralLinearGroup (Fin m) F)) :
        Matrix.GeneralLinearGroup (Fin m) F) = bruhatLeftUnip M ∧
      bruhatRightUnip (M * (u' : Matrix.GeneralLinearGroup (Fin m) F)) =
        bruhatRightUnip M * u' := by
  refine bruhatCoords_eq_of_eq (u := bruhatRightUnip M * u') ?_
  calc
    M * (u' : Matrix.GeneralLinearGroup (Fin m) F)
      = ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m (bruhatPerm M) *
          TauCeti.diagGL (bruhatDiag M) *
          (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) *
          (u' : Matrix.GeneralLinearGroup (Fin m) F) := by rw [← bruhat_spec M]
    _ = _ := by simp [mul_assoc]

private lemma bruhatCoords_mul_rightDiag {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) F)
    (d' : Fin m → Fˣ) :
    bruhatPerm (M * TauCeti.diagGL d') = bruhatPerm M ∧
      bruhatDiag (M * TauCeti.diagGL d') = bruhatDiag M * d' ∧
      (bruhatLeftUnip (M * TauCeti.diagGL d') : Matrix.GeneralLinearGroup (Fin m) F) =
        bruhatLeftUnip M ∧
      (bruhatRightUnip (M * TauCeti.diagGL d') : Matrix.GeneralLinearGroup (Fin m) F) =
        (TauCeti.diagGL d')⁻¹ * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
          TauCeti.diagGL d' := by
  let u' : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨(TauCeti.diagGL d')⁻¹ * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
      TauCeti.diagGL d', conj_inv_diagGL_mem_upperUnitriangular d' (bruhatRightUnip M)⟩
  have hM' : M * TauCeti.diagGL d' =
      (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m (bruhatPerm M) *
        TauCeti.diagGL (bruhatDiag M * d') * (u' : Matrix.GeneralLinearGroup (Fin m) F) := by
    nth_rw 1 [bruhat_spec M]
    rw [TauCeti.diagGL.map_mul]
    dsimp [u']
    group
  obtain ⟨hw, hd, hj, hu⟩ := bruhatCoords_eq_of_eq hM'
  exact ⟨hw, hd, hj, congrArg Subtype.val hu⟩

omit [Nontrivial Fˣ] in
private lemma stabilizer_conj_mem_upperUnitriangular {m : ℕ} (w : Equiv.Perm (Fin m))
    (d : Fin m → Fˣ) {h : Matrix.GeneralLinearGroup (Fin m) F}
    (hh : h ∈ TauCeti.unitriangularStabilizerGroup F w) :
    (titsWeyl F m w * TauCeti.diagGL d)⁻¹ * h * (titsWeyl F m w * TauCeti.diagGL d) ∈
      TauCeti.upperUnitriangularGroup (Fin m) F := by
  obtain ⟨hhU, hhw⟩ := TauCeti.mem_unitriangularStabilizerGroup_iff.mp hh
  let b : Matrix.GeneralLinearGroup (Fin m) F :=
    (TauCeti.permutationGL (k := F) w)⁻¹ * h * TauCeti.permutationGL (k := F) w
  have hbU : b ∈ TauCeti.upperUnitriangularGroup (Fin m) F := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
      rcases lt_or_gt_of_ne (w.injective.ne hji.ne') with hlt | hgt
      · exact hhw (w i) (w j) hlt (by simpa using hji)
      · exact hhU.isUpperTriangular hgt
    · rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
      exact hhU.apply_diag (w i)
  have hrew : (titsWeyl F m w * TauCeti.diagGL d)⁻¹ * h * (titsWeyl F m w * TauCeti.diagGL d) =
      (TauCeti.diagGL (titsSign F m w * d))⁻¹ * b * TauCeti.diagGL (titsSign F m w * d) := by
    rw [titsWeyl_def, TauCeti.diagGL.map_mul]
    dsimp [b]
    group
  rw [hrew]
  exact conj_inv_diagGL_mem_upperUnitriangular (titsSign F m w * d) ⟨b, hbU⟩

/-- Left multiplication of `M` by `u ∈ U` preserves `(bruhatPerm, bruhatDiag)` and factors
`u * bruhatLeftUnip M = j' * h'` in `U_w * U'_w`. -/
theorem exists_bruhat_leftUpper {m : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin m) F)
    (M : Matrix.GeneralLinearGroup (Fin m) F) :
    ∃ (j' : TauCeti.unitriangularInversionGroup F (bruhatPerm M))
      (h' : TauCeti.unitriangularStabilizerGroup F (bruhatPerm M))
      (a' : TauCeti.upperUnitriangularGroup (Fin m) F),
      (u : Matrix.GeneralLinearGroup (Fin m) F) * bruhatLeftUnip M =
        (j' : Matrix.GeneralLinearGroup (Fin m) F) * h' ∧
      (a' : Matrix.GeneralLinearGroup (Fin m) F) =
        (titsWeyl F m (bruhatPerm M) * TauCeti.diagGL (bruhatDiag M))⁻¹ * h' *
          (titsWeyl F m (bruhatPerm M) * TauCeti.diagGL (bruhatDiag M)) ∧
      bruhatPerm ((u : Matrix.GeneralLinearGroup (Fin m) F) * M) = bruhatPerm M ∧
      bruhatDiag ((u : Matrix.GeneralLinearGroup (Fin m) F) * M) = bruhatDiag M ∧
      (bruhatLeftUnip ((u : Matrix.GeneralLinearGroup (Fin m) F) * M) :
        Matrix.GeneralLinearGroup (Fin m) F) = j' ∧
      bruhatRightUnip ((u : Matrix.GeneralLinearGroup (Fin m) F) * M) =
        a' * bruhatRightUnip M := by
  let w := bruhatPerm M
  let d := bruhatDiag M
  have huj : (u : Matrix.GeneralLinearGroup (Fin m) F) * bruhatLeftUnip M ∈
      (TauCeti.upperUnitriangularGroup (Fin m) F : Set _) :=
    mul_mem u.2 (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w
      (bruhatLeftUnip M).2)
  rw [← TauCeti.coe_unitriangularInversionGroup_mul_coe_unitriangularStabilizerGroup w] at huj
  obtain ⟨j₁, hj₁, h₁, hh₁, hjh⟩ := Set.mem_mul.mp huj
  let a₁ : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨(titsWeyl F m w * TauCeti.diagGL d)⁻¹ * h₁ * (titsWeyl F m w * TauCeti.diagGL d),
      stabilizer_conj_mem_upperUnitriangular w d hh₁⟩
  have hfac : (u : Matrix.GeneralLinearGroup (Fin m) F) * M =
      j₁ * titsWeyl F m w * TauCeti.diagGL d *
        ((a₁ * bruhatRightUnip M : TauCeti.upperUnitriangularGroup (Fin m) F) :
          Matrix.GeneralLinearGroup (Fin m) F) := by
    nth_rw 1 [bruhat_spec M]
    have hmul : (u : Matrix.GeneralLinearGroup (Fin m) F) *
        ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
          TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) =
        ((u : Matrix.GeneralLinearGroup (Fin m) F) * bruhatLeftUnip M) *
          (titsWeyl F m w * TauCeti.diagGL d) * bruhatRightUnip M := by group
    rw [hmul, ← hjh]
    dsimp [a₁]
    group
  obtain ⟨hw, hd, hj, hu_r⟩ := bruhatCoords_eq_of_eq (j := ⟨j₁, hj₁⟩) hfac
  exact ⟨⟨j₁, hj₁⟩, ⟨h₁, hh₁⟩, a₁, hjh.symm, rfl, hw, hd, hj, hu_r⟩

/-- Unipotent peeling on the left: if `u₀ ∈ U` vanishes at `(l, l + 1)`, then `L_l` conjugates
`L_{u₀}` to `L_{n(s_l) u₀ n(s_l)⁻¹}`. -/
theorem bruhatLeftWeyl_comp_leftUpper_of_zero (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (u₀ : TauCeti.upperUnitriangularGroup (Fin m) F)
    (hu₀ : ((u₀ : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩ = 0) :
    bruhatLeftWeyl s l hl * bruhatLeftUpper u₀ =
      bruhatLeftUpper
        ⟨titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩) *
            (u₀ : Matrix.GeneralLinearGroup (Fin m) F) *
            (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩))⁻¹,
          (conj_titsWeyl_swap_mem_upperUnitriangular rfl u₀.2 hu₀).1⟩ *
        bruhatLeftWeyl s l hl := by
  ext ⟨M, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatLeftWeyl_apply,
    bruhatLeftUpper_apply, Prod.mk.injEq]
  refine ⟨by group, ?_⟩
  obtain ⟨j', h', _, hjh, _, hw, hd, hj, _⟩ := exists_bruhat_leftUpper u₀ M
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  have hl_lt : l₀ < l' := Fin.lt_def.mpr (Nat.lt_succ_self l)
  have hsum : ((u₀ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' +
      ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) l₀ l' =
      ((j' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' +
        ((h' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' := by
    have hmat := congrArg (fun g : Matrix.GeneralLinearGroup (Fin m) F ↦
      (g : Matrix (Fin m) (Fin m) F) l₀ l') hjh
    rw [Units.val_mul, Units.val_mul,
      upperUnitriangular_mul_adj_apply rfl (TauCeti.UpperUnitriangularGroup.mem_iff.mp u₀.2)
        (TauCeti.mem_unitriangularInversionGroup_iff.mp (bruhatLeftUnip M).2).1,
      upperUnitriangular_mul_adj_apply rfl (TauCeti.mem_unitriangularInversionGroup_iff.mp j'.2).1
        (TauCeti.mem_unitriangularStabilizerGroup_iff.mp h'.2).1] at hmat
    exact hmat
  have hr_eq : ((bruhatLeftUnip ((u₀ : Matrix.GeneralLinearGroup (Fin m) F) * M) :
      Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' =
      ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) l₀ l' := by
    rw [hj]
    rcases lt_or_gt_of_ne ((bruhatPerm M).symm.injective.ne hl_lt.ne) with hlt | hgt
    · rw [(TauCeti.mem_unitriangularInversionGroup_iff.mp j'.2).2 l₀ l' hl_lt hlt,
        (TauCeti.mem_unitriangularInversionGroup_iff.mp (bruhatLeftUnip M).2).2 l₀ l' hl_lt hlt]
    · have hh0 := (TauCeti.mem_unitriangularStabilizerGroup_iff.mp h'.2).2 l₀ l' hl_lt hgt
      rw [hu₀, zero_add, hh0, add_zero] at hsum
      exact hsum.symm
  exact congrArg (z * ·) (bruhatLeftWeylFactor_congr s l hl hw hd hr_eq)

omit [CommGroup A] [Nontrivial Fˣ] in
/-- Left and right unipotent Bruhat permutations commute. -/
theorem bruhatLeftUpper_comm_rightUpper {m : ℕ}
    (u u' : TauCeti.upperUnitriangularGroup (Fin m) F) :
    Commute (bruhatLeftUpper (A := A) u) (bruhatRightUpper u') := by
  ext ⟨M, z⟩ : 1
  simp [mul_assoc]

/-- Left unipotent and right diagonal Bruhat permutations commute. -/
theorem bruhatLeftUpper_comm_rightDiag (s : Fˣ → Fˣ → A) {m : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) (d' : Fin m → Fˣ) :
    Commute (bruhatLeftUpper u) (bruhatRightDiag s d') := by
  ext ⟨M, z⟩ : 1
  obtain ⟨_, _, _, _, _, _, hd, _, _⟩ := exists_bruhat_leftUpper u M
  simp [mul_assoc, hd]

/-- Left unipotent and right adjacent Weyl Bruhat permutations commute. -/
theorem bruhatLeftUpper_comm_rightWeyl (s : Fˣ → Fˣ → A) {m : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) (k : ℕ) (hk : k + 1 < m) :
    Commute (bruhatLeftUpper u) (bruhatRightWeyl s k hk) := by
  ext ⟨M, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatLeftUpper_apply,
    bruhatRightWeyl_apply, mul_assoc, Prod.mk.injEq, true_and]
  congr 1
  obtain ⟨_, h', a', _, ha', hw, hd, _, hu_r⟩ := exists_bruhat_leftUpper u M
  refine (bruhatRightWeylFactor_congr s k hk hw hd fun hlt ↦ ?_).symm
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  have hk_ne : k₀ ≠ k' := (Fin.lt_def.mpr (Nat.lt_succ_self k)).ne
  have hgt : bruhatPerm M k' < bruhatPerm M k₀ :=
    lt_of_le_of_ne (not_lt.mp hlt) ((bruhatPerm M).injective.ne hk_ne).symm
  have ha'_zero : ((a' : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) k₀ k' = 0 := by
    have hhU := (TauCeti.mem_unitriangularStabilizerGroup_iff.mp h'.2).1
    let b : Matrix.GeneralLinearGroup (Fin m) F :=
      (TauCeti.permutationGL (k := F) (bruhatPerm M))⁻¹ * h' *
        TauCeti.permutationGL (k := F) (bruhatPerm M)
    have hb0 : (b : Matrix (Fin m) (Fin m) F) k₀ k' = 0 := by
      rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
      exact hhU.isUpperTriangular hgt
    have hrew : (a' : Matrix.GeneralLinearGroup (Fin m) F) =
        (TauCeti.diagGL (titsSign F m (bruhatPerm M) * bruhatDiag M))⁻¹ * b *
          TauCeti.diagGL (titsSign F m (bruhatPerm M) * bruhatDiag M) := by
      rw [ha', titsWeyl_def, TauCeti.diagGL.map_mul]
      dsimp [b]
      group
    rw [hrew, conj_inv_diagGL_entry, hb0, mul_zero, zero_mul]
  rw [hu_r, Subgroup.coe_mul, Units.val_mul,
    upperUnitriangular_mul_adj_apply rfl (TauCeti.UpperUnitriangularGroup.mem_iff.mp a'.2)
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp (bruhatRightUnip M).2),
    ha'_zero, zero_add]

/-- Left adjacent Weyl and right unipotent Bruhat permutations commute. -/
theorem bruhatLeftWeyl_comm_rightUpper (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (u' : TauCeti.upperUnitriangularGroup (Fin m) F) :
    Commute (bruhatLeftWeyl s l hl) (bruhatRightUpper u') := by
  ext ⟨M, z⟩ : 1
  obtain ⟨hw, hd, hj, _⟩ := bruhatCoords_mul_rightUpper M u'
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatLeftWeyl_apply,
    bruhatRightUpper_apply, mul_assoc, Prod.mk.injEq, true_and]
  exact congrArg (z * ·) (bruhatLeftWeylFactor_congr s l hl hw hd (by rw [hj]))

/-- Tits–Bruhat `(w, d)` coordinates of `titsWeyl F m s_l * M` in all three cell cases. -/
theorem bruhatCoords_mul_leftWeyl {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F) :
    let l₀ : Fin m := ⟨l, by omega⟩
    let l' : Fin m := ⟨l + 1, hl⟩
    let s_l : Equiv.Perm (Fin m) := Equiv.swap l₀ l'
    let w := bruhatPerm M
    let d := bruhatDiag M
    let r : F := ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) l₀ l'
    let W_l := titsWeyl F m s_l
    (r = 0 → w.symm l₀ < w.symm l' →
        bruhatPerm (W_l * M) = s_l * w ∧ bruhatDiag (W_l * M) = d) ∧
      (r = 0 → w.symm l' < w.symm l₀ →
        bruhatPerm (W_l * M) = s_l * w ∧
          bruhatDiag (W_l * M) = (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(s_l * w)) * d) ∧
      (∀ hr : r ≠ 0,
        let ur := Units.mk0 r hr
        bruhatPerm (W_l * M) = w ∧
          bruhatDiag (W_l * M) = (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑w) * d) := by
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  have hll' : l₀.val + 1 = l'.val := by rfl
  have hl_lt : l₀ < l' := Fin.lt_def.mpr (Nat.lt_succ_self l)
  have hlne : l₀ ≠ l' := hl_lt.ne
  let s_l : Equiv.Perm (Fin m) := Equiv.swap l₀ l'
  let w := bruhatPerm M
  let d := bruhatDiag M
  let r : F := ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) l₀ l'
  let W_l := titsWeyl F m s_l
  refine ⟨fun hr hlt ↦ ?_, fun hr hgt ↦ ?_, fun hr ↦ ?_⟩
  · have hu₁ : W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹ ∈
        TauCeti.upperUnitriangularGroup (Fin m) F :=
      (conj_titsWeyl_swap_mem_upperUnitriangular hll'
        (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w (bruhatLeftUnip M).2)
        hr).1
    let M₁ := titsWeyl F m (s_l * w) * TauCeti.diagGL d *
      (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := s_l * w) (d := d) (j := 1)
      (u := bruhatRightUnip M) (by simp [M₁])
    have hprod : W_l * M =
        ((⟨W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹, hu₁⟩ :
          TauCeti.upperUnitriangularGroup (Fin m) F) :
          Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      have hsw := titsWeyl_swap_mul_of_lt F hll' hlt
      dsimp only [W_l, M₁, s_l, w, d] at hsw ⊢
      rw [← hsw]
      group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ :=
      exists_bruhat_leftUpper
        ⟨W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹, hu₁⟩ M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩
  · have hu₁ : W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹ ∈
        TauCeti.upperUnitriangularGroup (Fin m) F :=
      (conj_titsWeyl_swap_mem_upperUnitriangular hll'
        (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w (bruhatLeftUnip M).2)
        hr).1
    let d₁ := (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(s_l * w)) * d
    let M₁ := titsWeyl F m (s_l * w) * TauCeti.diagGL d₁ *
      (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := s_l * w) (d := d₁) (j := 1)
      (u := bruhatRightUnip M) (by simp [M₁])
    have hsw : W_l * titsWeyl F m w * TauCeti.diagGL d =
        titsWeyl F m (s_l * w) * TauCeti.diagGL d₁ := by
      have h1 := titsWeyl_swap_mul_of_gt F hll' hgt
      have h2' : TauCeti.diagGL (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)) * titsWeyl F m (s_l * w) =
          titsWeyl F m (s_l * w) *
            TauCeti.diagGL (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(s_l * w)) := by
        rw [← titsWeyl_inv_conj_diagGL F (s_l * w) (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ))]
        group
      dsimp only [W_l, d₁, s_l, w, d] at h1 h2' ⊢
      rw [h1, h2', mul_assoc, ← TauCeti.diagGL.map_mul]
    have hprod : W_l * M =
        ((⟨W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹, hu₁⟩ :
          TauCeti.upperUnitriangularGroup (Fin m) F) :
          Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      dsimp only [M₁, w, d] at hsw ⊢
      calc
        W_l * ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
            titsWeyl F m (bruhatPerm M) * TauCeti.diagGL (bruhatDiag M) *
            (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F))
          = (W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹) *
              (W_l * titsWeyl F m (bruhatPerm M) * TauCeti.diagGL (bruhatDiag M)) *
              (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) := by group
        _ = _ := by
            rw [hsw]
            group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ :=
      exists_bruhat_leftUpper
        ⟨W_l * (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * W_l⁻¹, hu₁⟩ M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩
  · have hgt : w.symm l' < w.symm l₀ := by
      rcases lt_or_gt_of_ne (w.symm.injective.ne hlne) with hlt' | hgt'
      · exact False.elim (hr ((TauCeti.mem_unitriangularInversionGroup_iff.mp
          (bruhatLeftUnip M).2).2 l₀ l' hl_lt hlt'))
      · exact hgt'
    let ur := Units.mk0 r hr
    let u_vec := pairUnits l₀ l' (-ur⁻¹) (-ur)
    have her_mem := transvectionUnit_mem_upperUnitriangular hl_lt (-r)
    have hj_mem := TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w
      (bruhatLeftUnip M).2
    let j₀ : Matrix.GeneralLinearGroup (Fin m) F :=
      (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
        TauCeti.transvectionUnit hlne (-r)
    have hj₀_zero : (j₀ : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
      rw [Units.val_mul, upperUnitriangular_mul_adj_apply hll'
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp hj_mem)
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp her_mem)]
      change r + (TauCeti.transvectionUnit hlne (-r) : Matrix (Fin m) (Fin m) F) l₀ l' = 0
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hlne]
    let u_left : TauCeti.upperUnitriangularGroup (Fin m) F :=
      ⟨(W_l * j₀ * W_l⁻¹) * TauCeti.transvectionUnit hlne (-r⁻¹),
        mul_mem ((conj_titsWeyl_swap_mem_upperUnitriangular hll' (mul_mem hj_mem her_mem)
          hj₀_zero).1) (transvectionUnit_mem_upperUnitriangular hl_lt (-r⁻¹))⟩
    let c_right : F :=
      (((titsSign F m w (w.symm l'))⁻¹ : Fˣ) : F) * r⁻¹ * (titsSign F m w (w.symm l₀) : F)
    let u_mid : TauCeti.upperUnitriangularGroup (Fin m) F :=
      ⟨(TauCeti.diagGL d)⁻¹ * TauCeti.transvectionUnit hgt.ne c_right * TauCeti.diagGL d,
        conj_inv_diagGL_mem_upperUnitriangular d
          ⟨_, transvectionUnit_mem_upperUnitriangular hgt c_right⟩⟩
    let d₁ := (u_vec ∘ ⇑w) * d
    let M₁ := titsWeyl F m w * TauCeti.diagGL d₁ *
      ((u_mid * bruhatRightUnip M : TauCeti.upperUnitriangularGroup (Fin m) F) :
        Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w) (d := d₁) (j := 1)
      (u := u_mid * bruhatRightUnip M) (by simp [M₁])
    have hj_split : (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) =
        j₀ * TauCeti.transvectionUnit hlne r := by
      dsimp [j₀]
      rw [mul_assoc, ← TauCeti.transvectionUnit_add, neg_add_cancel,
        TauCeti.transvectionUnit_zero, mul_one]
    have hd_move : TauCeti.diagGL u_vec * titsWeyl F m w =
        titsWeyl F m w * TauCeti.diagGL (u_vec ∘ ⇑w) := by
      rw [← titsWeyl_inv_conj_diagGL F w u_vec]
      group
    have he_move : TauCeti.transvectionUnit hlne.symm (r⁻¹) * titsWeyl F m w =
        titsWeyl F m w * TauCeti.transvectionUnit hgt.ne c_right := by
      rw [← titsWeyl_inv_conj_transvectionUnit F w hlne.symm (r⁻¹)]
      group
    have hcell : W_l * TauCeti.transvectionUnit hlne r =
        TauCeti.transvectionUnit hlne (-r⁻¹) * TauCeti.diagGL u_vec *
          TauCeti.transvectionUnit hlne.symm (r⁻¹) :=
      titsWeyl_swap_mul_transvectionUnit_eq hll' hr
    have hprod : W_l * M = (u_left : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      change W_l * ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
        TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) = _
      rw [hj_split]
      calc
        W_l * (j₀ * TauCeti.transvectionUnit hlne r * titsWeyl F m w *
            TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F))
          = (W_l * j₀ * W_l⁻¹) * (W_l * TauCeti.transvectionUnit hlne r) *
              titsWeyl F m w * TauCeti.diagGL d *
              (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) := by group
        _ = (u_left : Matrix.GeneralLinearGroup (Fin m) F) *
              (TauCeti.diagGL u_vec * (TauCeti.transvectionUnit hlne.symm (r⁻¹) *
                titsWeyl F m w)) * TauCeti.diagGL d *
              (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hcell]
            dsimp [u_left]
            group
        _ = (u_left : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
            rw [he_move, ← mul_assoc (TauCeti.diagGL u_vec), hd_move]
            dsimp [M₁, d₁, u_mid]
            rw [TauCeti.diagGL.map_mul]
            group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ := exists_bruhat_leftUpper u_left M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩

/-- Left adjacent Weyl and right diagonal Bruhat permutations commute. -/
theorem bruhatLeftWeyl_comm_rightDiag {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (l : ℕ) (hl : l + 1 < m) (d' : Fin m → Fˣ) :
    Commute (bruhatLeftWeyl s l hl) (bruhatRightDiag s d') := by
  classical
  ext ⟨M, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatLeftWeyl_apply,
    bruhatRightDiag_apply, mul_assoc, Prod.mk.injEq, true_and]
  congr 1
  obtain ⟨hwR, hdR, hjR, _⟩ := bruhatCoords_mul_rightDiag M d'
  obtain ⟨hL1, hL2, hL3⟩ := bruhatCoords_mul_leftWeyl l hl M
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  have hrR : ((bruhatLeftUnip (M * TauCeti.diagGL d') :
      Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' =
      ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) l₀ l' := by rw [hjR]
  by_cases hr₁ : ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) l₀ l' = 0
  · have hr₂ : ((bruhatLeftUnip (M * TauCeti.diagGL d') :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = 0 :=
      hrR.trans hr₁
    by_cases hlt : (bruhatPerm M).symm l₀ < (bruhatPerm M).symm l'
    · have hf1 : bruhatLeftWeylFactor s l hl (M * TauCeti.diagGL d') = 1 := by
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
        simp [hwR, hr₂, hlt]
      have hf2 : bruhatLeftWeylFactor s l hl M = 1 := by
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
        simp [hr₁, hlt]
      rw [hf1, hf2, (hL1 hr₁ hlt).2, one_mul, mul_one]
    · have hgt : (bruhatPerm M).symm l' < (bruhatPerm M).symm l₀ :=
        lt_of_le_of_ne (not_lt.mp hlt)
          ((bruhatPerm M).symm.injective.ne (Fin.lt_def.mpr (Nat.lt_succ_self l)).ne).symm
      have hf1 : bruhatLeftWeylFactor s l hl (M * TauCeti.diagGL d') =
          weylTorusCocycle s m (Equiv.swap l₀ l' * bruhatPerm M)
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)) *
          torusCocycle s m
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(Equiv.swap l₀ l' * bruhatPerm M))
            (bruhatDiag M * d') := by
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
        simp [hwR, hdR, hr₂, hlt]
      have hf2 : bruhatLeftWeylFactor s l hl M =
          weylTorusCocycle s m (Equiv.swap l₀ l' * bruhatPerm M)
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)) *
          torusCocycle s m
            (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(Equiv.swap l₀ l' * bruhatPerm M))
            (bruhatDiag M) := by
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
        simp [hr₁, hlt]
      rw [hf1, hf2, (hL2 hr₁ hgt).2, mul_assoc, torusCocycle_cocycle hs]
      set η := weylTorusCocycle s m (Equiv.swap l₀ l' * bruhatPerm M)
        (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ))
      set c₁ := torusCocycle s m (bruhatDiag M) d'
      set c₂ := torusCocycle s m
        (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(Equiv.swap l₀ l' * bruhatPerm M))
        (bruhatDiag M * d')
      exact mul_left_comm c₁ η c₂
  · have hr₂ : ((bruhatLeftUnip (M * TauCeti.diagGL d') :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' ≠ 0 :=
      hrR ▸ hr₁
    let ur := Units.mk0 _ hr₁
    have hu : ∀ h, Units.mk0 (((bruhatLeftUnip (M * TauCeti.diagGL d') :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l') h = ur :=
      fun _ => Units.ext hrR
    have hf1 : bruhatLeftWeylFactor s l hl (M * TauCeti.diagGL d') =
        weylTorusCocycle s m (bruhatPerm M) (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
          torusCocycle s m (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑(bruhatPerm M))
            (bruhatDiag M * d') := by
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
      simp only [hr₂, ↓reduceDIte, hu, hwR, hdR]
    have hf2 : bruhatLeftWeylFactor s l hl M =
        weylTorusCocycle s m (bruhatPerm M) (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
          torusCocycle s m (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑(bruhatPerm M))
            (bruhatDiag M) := by
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
      simp only [hr₁, ↓reduceDIte]
      rfl
    rw [hf1, hf2, (hL3 hr₁).2, mul_assoc, torusCocycle_cocycle hs]
    set η := weylTorusCocycle s m (bruhatPerm M) (pairUnits l₀ l' (-ur⁻¹) (-ur))
    set c₁ := torusCocycle s m (bruhatDiag M) d'
    set c₂ := torusCocycle s m (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑(bruhatPerm M))
      (bruhatDiag M * d')
    exact mul_left_comm c₁ η c₂

/-- Tits–Bruhat `(w, d)` coordinates of `M * titsWeyl F m s_k` in all three cell cases. -/
theorem bruhatCoords_mul_rightWeyl {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F) :
    let k₀ : Fin m := ⟨k, by omega⟩
    let k' : Fin m := ⟨k + 1, hk⟩
    let s_k : Equiv.Perm (Fin m) := Equiv.swap k₀ k'
    let w := bruhatPerm M
    let d := bruhatDiag M
    let q : F := ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) k₀ k'
    let W_k := titsWeyl F m s_k
    (w k₀ < w k' → bruhatPerm (M * W_k) = w * s_k ∧ bruhatDiag (M * W_k) = d ∘ ⇑s_k) ∧
      (w k' < w k₀ → q = 0 →
        bruhatPerm (M * W_k) = w * s_k ∧
          bruhatDiag (M * W_k) = pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) * (d ∘ ⇑s_k)) ∧
      (∀ _ : w k' < w k₀, ∀ hq : q ≠ 0,
        let qp := Units.mk0 q hq * d k₀ * (d k')⁻¹
        bruhatPerm (M * W_k) = w ∧
          bruhatDiag (M * W_k) = pairUnits k₀ k' (-qp) (-qp⁻¹) * (d ∘ ⇑s_k)) := by
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  have hkk' : k₀.val + 1 = k'.val := by rfl
  have hk_lt : k₀ < k' := Fin.lt_def.mpr (Nat.lt_succ_self k)
  have hkne : k₀ ≠ k' := hk_lt.ne
  let s_k : Equiv.Perm (Fin m) := Equiv.swap k₀ k'
  let w := bruhatPerm M
  let d := bruhatDiag M
  let q : F := ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) k₀ k'
  let W_k := titsWeyl F m s_k
  have heq_mem := transvectionUnit_mem_upperUnitriangular hk_lt (-q)
  let h₂ : Matrix.GeneralLinearGroup (Fin m) F :=
    TauCeti.transvectionUnit hkne (-q) * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)
  have hh₂_zero : (h₂ : Matrix (Fin m) (Fin m) F) k₀ k' = 0 := by
    rw [Units.val_mul, upperUnitriangular_mul_adj_apply hkk'
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp heq_mem)
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp (bruhatRightUnip M).2)]
    change (TauCeti.transvectionUnit hkne (-q) : Matrix (Fin m) (Fin m) F) k₀ k' + q = 0
    simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hkne]
  let h'₂ : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨W_k⁻¹ * h₂ * W_k,
      (conj_titsWeyl_swap_mem_upperUnitriangular hkk'
        (mul_mem heq_mem (bruhatRightUnip M).2) hh₂_zero).2⟩
  have hu_split : (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) =
      TauCeti.transvectionUnit hkne q * h₂ := by
    dsimp [h₂]
    rw [← mul_assoc, ← TauCeti.transvectionUnit_add, add_neg_cancel,
      TauCeti.transvectionUnit_zero, one_mul]
  let q' : F := (d k₀ : F) * q * (((d k')⁻¹ : Fˣ) : F)
  have hd_transv : TauCeti.diagGL d * TauCeti.transvectionUnit hkne q =
      TauCeti.transvectionUnit hkne q' * TauCeti.diagGL d := by
    rw [← TauCeti.diagGL_mul_transvectionUnit_mul_inv hkne d q]
    group
  have hd_weyl : TauCeti.diagGL d * W_k = W_k * TauCeti.diagGL (d ∘ ⇑s_k) := by
    dsimp [W_k]
    rw [← titsWeyl_inv_conj_diagGL F s_k d]
    group
  have hj_mem := TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w
    (bruhatLeftUnip M).2
  refine ⟨fun hlt ↦ ?_, fun hgt hq ↦ ?_, fun hgt hq ↦ ?_⟩
  · let c_l : F := (titsSign F m w k₀ : F) * q' * (((titsSign F m w k')⁻¹ : Fˣ) : F)
    have he_move : titsWeyl F m w * TauCeti.transvectionUnit hkne q' =
        TauCeti.transvectionUnit hlt.ne c_l * titsWeyl F m w := by
      rw [← titsWeyl_conj_transvectionUnit F w hkne q']
      group
    let u_l : TauCeti.upperUnitriangularGroup (Fin m) F :=
      ⟨(bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
        TauCeti.transvectionUnit hlt.ne c_l,
        mul_mem hj_mem (transvectionUnit_mem_upperUnitriangular hlt c_l)⟩
    let M₁ := titsWeyl F m (w * s_k) * TauCeti.diagGL (d ∘ ⇑s_k) *
      (h'₂ : Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w * s_k) (d := d ∘ ⇑s_k) (j := 1)
      (u := h'₂) (by simp [M₁])
    have hsw := titsWeyl_mul_swap_of_lt F hkk' hlt
    have hprod : M * W_k = (u_l : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      change ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
        TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) * W_k = _
      rw [hu_split]
      calc
        (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
            TauCeti.diagGL d * (TauCeti.transvectionUnit hkne q * h₂) * W_k
          = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
              (TauCeti.diagGL d * TauCeti.transvectionUnit hkne q) * (h₂ * W_k) := by group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
              (titsWeyl F m w * TauCeti.transvectionUnit hkne q') *
              (TauCeti.diagGL d * W_k) * (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hd_transv]
            dsimp [h'₂]
            group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
              TauCeti.transvectionUnit hlt.ne c_l * (titsWeyl F m w * W_k) *
              TauCeti.diagGL (d ∘ ⇑s_k) * (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [he_move, hd_weyl]
            group
        _ = (u_l : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
            dsimp [u_l, M₁, W_k, s_k, w] at hsw ⊢
            rw [hsw]
            group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ := exists_bruhat_leftUpper u_l M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩
  · change q = 0 at hq
    let d₁ := pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) * (d ∘ ⇑s_k)
    let M₁ := titsWeyl F m (w * s_k) * TauCeti.diagGL d₁ *
      (h'₂ : Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w * s_k) (d := d₁) (j := 1)
      (u := h'₂) (by simp [M₁])
    have hsw := titsWeyl_mul_swap_of_gt F hkk' hgt
    have hprod : M * W_k =
        ((⟨bruhatLeftUnip M, hj_mem⟩ : TauCeti.upperUnitriangularGroup (Fin m) F) :
          Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      change ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
        TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) * W_k = _
      rw [hu_split, hq, TauCeti.transvectionUnit_zero, one_mul]
      calc
        (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
            TauCeti.diagGL d * h₂ * W_k
          = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
              (TauCeti.diagGL d * W_k) * (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            dsimp [h'₂]
            group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
              (titsWeyl F m w * W_k) * TauCeti.diagGL (d ∘ ⇑s_k) *
              (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hd_weyl]
            group
        _ = _ := by
            dsimp [M₁, d₁, W_k, s_k, w] at hsw ⊢
            rw [hsw, TauCeti.diagGL.map_mul]
            group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ :=
      exists_bruhat_leftUpper ⟨bruhatLeftUnip M, hj_mem⟩ M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩
  · change q ≠ 0 at hq
    have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (d k₀).ne_zero hq) (d k')⁻¹.ne_zero
    let qp := Units.mk0 q hq * d k₀ * (d k')⁻¹
    have hqp_eq : Units.mk0 q' hq' = qp := Units.ext (by
      dsimp [q', qp]
      ring)
    let v_vec := pairUnits k₀ k' (-qp) (-qp⁻¹)
    have hcell : TauCeti.transvectionUnit hkne q' * W_k =
        TauCeti.transvectionUnit hkne.symm (q'⁻¹) * TauCeti.diagGL v_vec *
          TauCeti.transvectionUnit hkne (-q'⁻¹) := by
      simpa [W_k, s_k, v_vec, hqp_eq] using transvectionUnit_mul_titsWeyl_swap_eq hkk' hq'
    let c_l : F := (titsSign F m w k' : F) * q'⁻¹ * (((titsSign F m w k₀)⁻¹ : Fˣ) : F)
    have he_move : titsWeyl F m w * TauCeti.transvectionUnit hkne.symm (q'⁻¹) =
        TauCeti.transvectionUnit hgt.ne c_l * titsWeyl F m w := by
      rw [← titsWeyl_conj_transvectionUnit F w hkne.symm (q'⁻¹)]
      group
    let u_l : TauCeti.upperUnitriangularGroup (Fin m) F :=
      ⟨(bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
        TauCeti.transvectionUnit hgt.ne c_l,
        mul_mem hj_mem (transvectionUnit_mem_upperUnitriangular hgt c_l)⟩
    let u_r : TauCeti.upperUnitriangularGroup (Fin m) F :=
      ⟨(TauCeti.diagGL (d ∘ ⇑s_k))⁻¹ * TauCeti.transvectionUnit hkne (-q'⁻¹) *
        TauCeti.diagGL (d ∘ ⇑s_k),
        conj_inv_diagGL_mem_upperUnitriangular (d ∘ ⇑s_k)
          ⟨_, transvectionUnit_mem_upperUnitriangular hk_lt (-q'⁻¹)⟩⟩
    let d₁ := v_vec * (d ∘ ⇑s_k)
    let M₁ := titsWeyl F m w * TauCeti.diagGL d₁ *
      ((u_r * h'₂ : TauCeti.upperUnitriangularGroup (Fin m) F) :
        Matrix.GeneralLinearGroup (Fin m) F)
    have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w) (d := d₁) (j := 1)
      (u := u_r * h'₂) (by simp [M₁])
    have hh₂_move : h₂ * W_k = W_k * (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
      dsimp [h'₂]
      group
    have hprod : M * W_k = (u_l : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
      nth_rw 1 [bruhat_spec M]
      change ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
        TauCeti.diagGL d * (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F)) * W_k = _
      rw [hu_split]
      calc
        (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
            TauCeti.diagGL d * (TauCeti.transvectionUnit hkne q * h₂) * W_k
          = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
              (TauCeti.diagGL d * TauCeti.transvectionUnit hkne q) * (h₂ * W_k) := by group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
              TauCeti.transvectionUnit hkne q' * (TauCeti.diagGL d * W_k) *
              (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hd_transv, hh₂_move]
            group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w *
              (TauCeti.transvectionUnit hkne q' * W_k) * TauCeti.diagGL (d ∘ ⇑s_k) *
              (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hd_weyl]
            group
        _ = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) *
              (titsWeyl F m w * TauCeti.transvectionUnit hkne.symm (q'⁻¹)) *
              TauCeti.diagGL v_vec * TauCeti.transvectionUnit hkne (-q'⁻¹) *
              TauCeti.diagGL (d ∘ ⇑s_k) * (h'₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
            rw [hcell]
            group
        _ = (u_l : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
            rw [he_move]
            dsimp [u_l, M₁, d₁, u_r]
            rw [TauCeti.diagGL.map_mul]
            group
    obtain ⟨_, _, _, _, _, hw₁, hd₁, _, _⟩ := exists_bruhat_leftUpper u_l M₁
    exact ⟨by rw [hprod, hw₁, hM₁.1], by rw [hprod, hd₁, hM₁.2.1]⟩

/-- Unipotent peeling on the right: if `h₂ ∈ U` vanishes at `(k, k + 1)`, then `R_k` conjugates
`R_{h₂}` to `R_{n(s_k)⁻¹ h₂ n(s_k)}`. -/
theorem bruhatRightWeyl_comp_rightUpper_of_zero (s : Fˣ → Fˣ → A) {m : ℕ} (k : ℕ)
    (hk : k + 1 < m) (h₂ : TauCeti.upperUnitriangularGroup (Fin m) F)
    (hh₂ : ((h₂ : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 0) :
    bruhatRightWeyl s k hk * bruhatRightUpper h₂ =
      bruhatRightUpper
        ⟨(titsWeyl F m (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))⁻¹ *
            (h₂ : Matrix.GeneralLinearGroup (Fin m) F) *
            titsWeyl F m (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩),
          (conj_titsWeyl_swap_mem_upperUnitriangular rfl h₂.2 hh₂).2⟩ *
        bruhatRightWeyl s k hk := by
  ext ⟨M, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatRightWeyl_apply,
    bruhatRightUpper_apply, Prod.mk.injEq]
  refine ⟨by group, ?_⟩
  obtain ⟨hw, hd, _, hu_r⟩ := bruhatCoords_mul_rightUpper M h₂
  refine congrArg (z * ·) (bruhatRightWeylFactor_congr s k hk hw hd fun _ ↦ ?_)
  rw [hu_r, Subgroup.coe_mul, Units.val_mul,
    upperUnitriangular_mul_adj_apply rfl
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp (bruhatRightUnip M).2)
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp h₂.2),
    hh₂, add_zero]

/-- Right Weyl-diagonal relation `R_k * R_{d'} = R_{d' ∘ s_k} * R_{s(d' k', -d' k₀)} * R_k`. -/
theorem bruhatRightWeyl_comp_rightDiag {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (k : ℕ) (hk : k + 1 < m) (d' : Fin m → Fˣ) :
    let k₀ : Fin m := ⟨k, by omega⟩
    let k' : Fin m := ⟨k + 1, hk⟩
    bruhatRightWeyl s k hk * bruhatRightDiag s d' =
      bruhatRightDiag s (d' ∘ ⇑(Equiv.swap k₀ k')) *
        bruhatRightCentral (s (d' k') (-d' k₀)) * bruhatRightWeyl s k hk := by
  classical
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  let s_k := Equiv.swap k₀ k'
  ext ⟨M, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, bruhatRightWeyl_apply,
    bruhatRightDiag_apply, bruhatRightCentral_apply, Prod.mk.injEq]
  have hd_move : M * TauCeti.diagGL d' * titsWeyl F m s_k =
      M * titsWeyl F m s_k * TauCeti.diagGL (d' ∘ ⇑s_k) := by
    rw [mul_assoc M, ← titsWeyl_inv_conj_diagGL F s_k d']
    group
  refine ⟨hd_move, ?_⟩
  suffices h : torusCocycle s m (bruhatDiag M) d' *
      bruhatRightWeylFactor s k hk (M * TauCeti.diagGL d') =
      bruhatRightWeylFactor s k hk M * s (d' k') (-d' k₀) *
        torusCocycle s m (bruhatDiag (M * titsWeyl F m s_k)) (d' ∘ ⇑s_k) by
    calc
      z * torusCocycle s m (bruhatDiag M) d' *
          bruhatRightWeylFactor s k hk (M * TauCeti.diagGL d')
        = z * (torusCocycle s m (bruhatDiag M) d' *
            bruhatRightWeylFactor s k hk (M * TauCeti.diagGL d')) := by simp only [mul_assoc]
      _ = z * (bruhatRightWeylFactor s k hk M * s (d' k') (-d' k₀) *
            torusCocycle s m (bruhatDiag (M * titsWeyl F m s_k)) (d' ∘ ⇑s_k)) := by rw [h]
      _ = _ := by
          dsimp only [k₀, k', s_k]
          simp only [mul_assoc]
  obtain ⟨hwD, hdD, _, huD⟩ := bruhatCoords_mul_rightDiag M d'
  obtain ⟨hR1, hR2, hR3⟩ := bruhatCoords_mul_rightWeyl k hk M
  let d := bruhatDiag M
  have hswap_rat : torusCocycle s m d d' * s ((d * d') k') (-((d * d') k₀)) =
      s (d k') (-d k₀) * s (d' k') (-d' k₀) * torusCocycle s m (d ∘ ⇑s_k) (d' ∘ ⇑s_k) := by
    have h1 := torusCocycle_mul_weylTorusCocycle hs m s_k d d'
    rwa [weylTorusCocycle_swap s (k := k₀) (k' := k') rfl,
      weylTorusCocycle_swap s (k := k₀) (k' := k') rfl,
      weylTorusCocycle_swap s (k := k₀) (k' := k') rfl] at h1
  have hqD : ((bruhatRightUnip (M * TauCeti.diagGL d') :
      Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k' =
      (((d' k₀)⁻¹ : Fˣ) : F) *
        ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) k₀ k' * (d' k' : F) := by
    rw [huD, conj_inv_diagGL_entry]
  rw [bruhatRightWeylFactor_eq s k hk _ k₀ k' rfl rfl,
    bruhatRightWeylFactor_eq s k hk _ k₀ k' rfl rfl]
  simp only [hwD, hdD]
  split_ifs with hlt hq₂ hq₁ hq₁
  · rw [(hR1 hlt).2]
    exact hswap_rat
  · have hgt : bruhatPerm M k' < bruhatPerm M k₀ :=
      lt_of_le_of_ne (not_lt.mp hlt)
        ((bruhatPerm M).injective.ne (Fin.lt_def.mpr (Nat.lt_succ_self k)).ne).symm
    rw [(hR2 hgt hq₁).2]
    have hcomp_mul : (d * d') ∘ ⇑s_k = (d ∘ ⇑s_k) * (d' ∘ ⇑s_k) := by rfl
    rw [hcomp_mul, ← mul_assoc (torusCocycle s m d d'), hswap_rat]
    have hcoc := torusCocycle_cocycle hs m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ))
      (d ∘ ⇑s_k) (d' ∘ ⇑s_k)
    set a₁ := s (d k') (-d k₀)
    set a₂ := s (d' k') (-d' k₀)
    set b₁ := torusCocycle s m (d ∘ ⇑s_k) (d' ∘ ⇑s_k)
    set b₂ := torusCocycle s m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ))
      ((d ∘ ⇑s_k) * (d' ∘ ⇑s_k))
    set c₁ := torusCocycle s m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) (d ∘ ⇑s_k)
    set c₂ := torusCocycle s m (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) * (d ∘ ⇑s_k)) (d' ∘ ⇑s_k)
    calc
      a₁ * a₂ * b₁ * b₂ = a₁ * a₂ * (b₁ * b₂) := by simp only [mul_assoc]
      _ = a₁ * a₂ * (c₁ * c₂) := by rw [← hcoc]
      _ = a₁ * c₁ * a₂ * c₂ := by rw [← mul_assoc, mul_assoc a₁, mul_comm a₂ c₁, ← mul_assoc]
  · rw [hqD] at hq₂
    have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hq₂).resolve_right (d' k').ne_zero)).resolve_left
      (d' k₀)⁻¹.ne_zero
    exact False.elim (hq₁ h0)
  · rw [hq₁, mul_zero, zero_mul] at hqD
    exact False.elim (hq₂ hqD)
  · have hgt : bruhatPerm M k' < bruhatPerm M k₀ :=
      lt_of_le_of_ne (not_lt.mp hlt)
        ((bruhatPerm M).injective.ne (Fin.lt_def.mpr (Nat.lt_succ_self k)).ne).symm
    have hqp_eq : Units.mk0 _ hq₂ * (d * d') k₀ * ((d * d') k')⁻¹ =
        Units.mk0 _ hq₁ * d k₀ * (d k')⁻¹ := Units.ext (by
      simp only [Units.val_mul, Pi.mul_apply, mul_inv_rev, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      rw [hqD, Units.val_inv_eq_inv_val]
      have _ : (d' k₀ : F) ≠ 0 := (d' k₀).ne_zero
      have _ : (d' k' : F) ≠ 0 := (d' k').ne_zero
      field_simp)
    rw [hqp_eq, (hR3 hgt hq₁).2]
    have hcomp_mul : (d * d') ∘ ⇑s_k = (d ∘ ⇑s_k) * (d' ∘ ⇑s_k) := by rfl
    let qp := Units.mk0 _ hq₁ * d k₀ * (d k')⁻¹
    rw [hcomp_mul, ← mul_assoc (torusCocycle s m d d'), hswap_rat]
    have hcoc := torusCocycle_cocycle hs m (pairUnits k₀ k' (-qp) (-qp⁻¹)) (d ∘ ⇑s_k) (d' ∘ ⇑s_k)
    set a₁ := s (d k') (-d k₀)
    set a₂ := s (d' k') (-d' k₀)
    set b₁ := torusCocycle s m (d ∘ ⇑s_k) (d' ∘ ⇑s_k)
    set b₂ := torusCocycle s m (pairUnits k₀ k' (-qp) (-qp⁻¹)) ((d ∘ ⇑s_k) * (d' ∘ ⇑s_k))
    set c₁ := torusCocycle s m (pairUnits k₀ k' (-qp) (-qp⁻¹)) (d ∘ ⇑s_k)
    set c₂ := torusCocycle s m (pairUnits k₀ k' (-qp) (-qp⁻¹) * (d ∘ ⇑s_k)) (d' ∘ ⇑s_k)
    calc
      a₁ * a₂ * b₁ * b₂ = a₁ * a₂ * (b₁ * b₂) := by simp only [mul_assoc]
      _ = a₁ * a₂ * (c₁ * c₂) := by rw [← hcoc]
      _ = a₁ * c₁ * a₂ * c₂ := by rw [← mul_assoc, mul_assoc a₁, mul_comm a₂ c₁, ← mul_assoc]

end BruhatBimodule

end PaperLib.Algebra.KTheory
