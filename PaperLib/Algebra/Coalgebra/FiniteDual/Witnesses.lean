module

public import PaperLib.Algebra.Coalgebra.FiniteDual
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import Mathlib.GroupTheory.Perm.Sign

/-!
# Explicit Witnesses for Sweedler's Finite Dual over `ℚ`

Provides nontrivial infinite-dimensional, negative lacunary, and noncommutative/noncocommutative
finite-dimensional witnesses for Sweedler's finite dual `Algebra.FiniteDual` over `ℚ`, proved
under standard Lean axioms.

## Main declarations

- `Algebra.FiniteDual.intGroupChar`, `Algebra.FiniteDual.intGroupChar_single`,
  `Algebra.FiniteDual.intGroupChar_isGroupLike`, `Algebra.FiniteDual.intGroupChar_mul`,
  `Algebra.FiniteDual.intGroupChar_antipode`, `Algebra.FiniteDual.intGroupChar_two_witness`:
  group-like characters on the infinite-dimensional Hopf algebra `ℚ[ℤ]`, their evaluation,
  multiplicativity, antipode, and nontrivial unit witness.
- `Algebra.FiniteDual.lacunaryIntGroupFunctional`,
  `Algebra.FiniteDual.lacunaryIntGroupFunctional_single`,
  `Algebra.FiniteDual.lacunaryIntGroupFunctional_notMem_sweedlerFiniteDual`:
  explicit lacunary linear functional on `ℚ[ℤ]` outside `Algebra.sweedlerFiniteDual`.
- `Algebra.FiniteDual.permSignChar`, `Algebra.FiniteDual.permSignChar_single`,
  `Algebra.FiniteDual.permSignChar_witness`, `Algebra.FiniteDual.permFiniteDual_not_isCocomm`,
  `Algebra.FiniteDual.doubleFiniteDual_perm_noncomm`:
  order-2 group-like sign character on `ℚ[S₃]`, failure of cocommutativity of `ℚ[S₃]°`, and
  noncommutativity of the double finite dual `(ℚ[S₃]°)°`.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra.FiniteDual

section Witnesses

private lemma monoidAlgebra_ext_single_one {G : Type*} [Monoid G]
    {f g : FiniteDual ℚ (MonoidAlgebra ℚ G)}
    (h : ∀ x : G, f (MonoidAlgebra.single x 1) = g (MonoidAlgebra.single x 1)) : f = g := by
  ext p; induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | single x r =>
      rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul, h x]

/-- Group-like algebra character on `MonoidAlgebra ℚ (Multiplicative ℤ)` induced by `u : ℚˣ`. -/
noncomputable def intGroupChar (u : ℚˣ) : FiniteDual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
  let mhom : Multiplicative ℤ →* ℚ :=
    { toFun := fun m ↦ (u : ℚ) ^ (Multiplicative.toAdd m), map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [zpow_add₀ (Units.ne_zero u)] }
  ⟨(MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) mhom).toLinearMap, algHomMem _⟩

/-- Evaluation of `intGroupChar u` on a basis term `MonoidAlgebra.single`. -/
@[simp, grind =] theorem intGroupChar_single (u : ℚˣ) (n : ℤ) (r : ℚ) :
    intGroupChar u (MonoidAlgebra.single (Multiplicative.ofAdd n) r) = r * (u : ℚ) ^ n := by
  simp [intGroupChar, MonoidAlgebra.lift_single]

/-- Each `intGroupChar u` is a group-like element of
`FiniteDual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))`. -/
theorem intGroupChar_isGroupLike (u : ℚˣ) : _root_.IsGroupLikeElem ℚ (intGroupChar u) := by
  let mhom : Multiplicative ℤ →* ℚ :=
    { toFun := fun m ↦ (u : ℚ) ^ (Multiplicative.toAdd m), map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [zpow_add₀ (Units.ne_zero u)] }
  exact (isGroupLikeElem_iff _).mpr ⟨MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) mhom, rfl⟩

/-- Multiplication of `intGroupChar` in `FiniteDual` reflects multiplication in `ℚˣ`. -/
@[simp] theorem intGroupChar_mul (u v : ℚˣ) :
    intGroupChar u * intGroupChar v = intGroupChar (u * v) := by
  refine monoidAlgebra_ext_single_one fun m ↦ ?_
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
  have hcom : Coalgebra.comul (R := ℚ) (MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℚ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd n) 1 ⊗ₜ[ℚ]
        MonoidAlgebra.single (Multiplicative.ofAdd n) 1 := by simp
  rw [mul_apply, hcom, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
  change intGroupChar u _ * intGroupChar v _ = _; simp [intGroupChar_single, mul_zpow]

/-- The antipode of `intGroupChar u` is `intGroupChar u⁻¹`. -/
@[simp] theorem intGroupChar_antipode (u : ℚˣ) :
    HopfAlgebra.antipode ℚ (intGroupChar u) = intGroupChar u⁻¹ := by
  refine monoidAlgebra_ext_single_one fun m ↦ ?_
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
  rw [antipode_apply]; change intGroupChar u (HopfAlgebra.antipode ℚ
    (MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℚ))) = _
  rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, ← ofAdd_neg,
    intGroupChar_single, intGroupChar_single, one_mul, one_mul, zpow_neg,
    Units.val_inv_eq_inv_val, inv_zpow]

/-- Nontriviality and unit witness on `FiniteDual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))`. -/
theorem intGroupChar_two_witness :
    let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
    intGroupChar u₂ ≠ 1 ∧ intGroupChar u₂ * intGroupChar u₂⁻¹ = 1 := by
  intro u₂; refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := DFunLike.congr_fun h (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
    rw [intGroupChar_single, one_apply, MonoidAlgebra.counit_single] at h1; norm_num [u₂] at h1
  · rw [intGroupChar_mul, mul_inv_cancel]
    exact monoidAlgebra_ext_single_one fun m ↦ by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m; simp [intGroupChar_single, one_apply]

/-- Lacunary functional on `MonoidAlgebra ℚ (Multiplicative ℤ)` taking value `1` on
`Multiplicative.ofAdd (2 ^ k)` and `0` elsewhere. -/
noncomputable def lacunaryIntGroupFunctional :
    Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
  let _ := Classical.decPred fun n : ℤ ↦ ∃ k : ℕ, n = (2 ^ k : ℤ)
  (Finsupp.lsum ℚ fun m : Multiplicative ℤ ↦
    if ∃ k : ℕ, Multiplicative.toAdd m = (2 ^ k : ℤ) then
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) else 0).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- Evaluation of `lacunaryIntGroupFunctional` on a basis term `MonoidAlgebra.single`. -/
@[simp, grind =] theorem lacunaryIntGroupFunctional_single (n : ℤ) (r : ℚ) :
    lacunaryIntGroupFunctional (MonoidAlgebra.single (Multiplicative.ofAdd n) r) =
      have := Classical.decPred fun x : ℤ ↦ ∃ k : ℕ, x = (2 ^ k : ℤ)
      if ∃ k : ℕ, n = (2 ^ k : ℤ) then r else 0 := by
  let _ := Classical.decPred fun x : ℤ ↦ ∃ k : ℕ, x = (2 ^ k : ℤ)
  change (Finsupp.lsum ℚ fun m : Multiplicative ℤ ↦
    if ∃ k : ℕ, Multiplicative.toAdd m = (2 ^ k : ℤ) then (LinearMap.id : ℚ →ₗ[ℚ] ℚ) else 0)
    (Finsupp.single (Multiplicative.ofAdd n) r) = _
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by split_ifs <;> simp)]
  simp only [toAdd_ofAdd]; split_ifs <;> rfl

/-- Negative witness: `lacunaryIntGroupFunctional` does **not** belong to
`Algebra.sweedlerFiniteDual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))`. -/
theorem lacunaryIntGroupFunctional_notMem_sweedlerFiniteDual :
    lacunaryIntGroupFunctional ∉ sweedlerFiniteDual ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) := by
  classical
  intro hf; rw [Algebra.mem_sweedlerFiniteDual] at hf; obtain ⟨I, _, hIf, hIfd⟩ := hf
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hIfd
    have : Module.Finite ℚ (MonoidAlgebra ℚ (Multiplicative ℤ) ⧸
        (⊥ : Ideal (MonoidAlgebra ℚ (Multiplicative ℤ)))) := hIfd
    have hker : LinearMap.ker ((⊥ : Ideal (MonoidAlgebra ℚ (Multiplicative ℤ))).mkQ.restrictScalars
        ℚ) = ⊥ := by ext; simp
    have : FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
      FiniteDimensional.of_injective _ (LinearMap.ker_eq_bot.mp hker)
    have : FiniteDimensional ℚ (Multiplicative ℤ →₀ ℚ) :=
      Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℚ)
    have : Fintype (Multiplicative ℤ) :=
      FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne : Module.Basis _ ℚ _)
    have : Finite ℤ := Finite.of_injective _ Multiplicative.ofAdd.injective
    exact not_finite ℤ
  obtain ⟨P, hPI, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
  let fP : Multiplicative ℤ →₀ ℚ := MonoidAlgebra.coeffLinearEquiv ℚ P
  have hsupp : fP.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h ↦
    hP0 ((MonoidAlgebra.coeffLinearEquiv ℚ).injective (by simpa [fP] using h))
  let m₀ := fP.support.max' hsupp; let d := Multiplicative.toAdd m₀
  let b := Multiplicative.toAdd (fP.support.min' hsupp); let k := (d - b).toNat + 1
  have hbd : ∀ m ∈ fP.support, b ≤ Multiplicative.toAdd m ∧ Multiplicative.toAdd m ≤ d :=
    fun m hm ↦ ⟨fP.support.min'_le m hm, fP.support.le_max' m hm⟩
  have hk_pow : (d - b : ℤ) < (2 : ℤ) ^ k := by
    have h1 : ((d - b).toNat : ℤ) < (2 : ℤ) ^ k := by
      exact_mod_cast lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  have hk_pow' : (2 : ℤ) ^ k + d - b < (2 : ℤ) ^ (k + 1) := by
    have h2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by ring
    omega
  let shift : ℤ := (2 : ℤ) ^ (k + 1) - d
  have hQ0 : lacunaryIntGroupFunctional (MonoidAlgebra.single (Multiplicative.ofAdd shift) 1 * P) =
      0 := LinearMap.mem_ker.mp
    (hIf (I.mul_mem_left (MonoidAlgebra.single (Multiplicative.ofAdd shift) 1) hPI))
  have hP_sum : P = ∑ m ∈ fP.support, MonoidAlgebra.single m (fP m) := by
    conv_lhs =>
      rw [← (MonoidAlgebra.coeffLinearEquiv ℚ).symm_apply_apply P]
      change (MonoidAlgebra.coeffLinearEquiv ℚ).symm fP
      rw [← Finsupp.sum_single fP, Finsupp.sum, map_sum]
    rfl
  have hQ_eq : MonoidAlgebra.single (Multiplicative.ofAdd shift) 1 * P = ∑ m ∈ fP.support,
      MonoidAlgebra.single (Multiplicative.ofAdd (shift + Multiplicative.toAdd m)) (fP m) := by
    conv_lhs => rw [hP_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [MonoidAlgebra.single_mul_single, one_mul]; rfl
  rw [hQ_eq, map_sum] at hQ0; have hm₀_mem := fP.support.max'_mem hsupp
  rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ by
      rw [lacunaryIntGroupFunctional_single]; split_ifs with hex
      · obtain ⟨j, hj⟩ := hex
        have : Multiplicative.toAdd m < d :=
          lt_of_le_of_ne (hbd m hm).2 fun heq ↦ hne (Multiplicative.toAdd.injective heq)
        have hlo : k < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
          (by exact_mod_cast (show (2 : ℤ) ^ k < (2 : ℤ) ^ j by have := (hbd m hm).1; omega))
        have hhi : j < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
          (by exact_mod_cast (show (2 : ℤ) ^ j < (2 : ℤ) ^ (k + 1) by omega))
        omega
      · rfl) (fun hnot ↦ False.elim (hnot hm₀_mem)), lacunaryIntGroupFunctional_single] at hQ0
  split_ifs at hQ0 with htop
  · exact Finsupp.mem_support_iff.mp hm₀_mem hQ0
  · exact htop ⟨k + 1, by simp [shift, d]⟩

/-- Nontrivial group-like sign character on `MonoidAlgebra ℚ (Equiv.Perm (Fin 3))`. -/
noncomputable def permSignChar : FiniteDual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) :=
  let φ := MonoidAlgebra.lift ℚ ℚ (Equiv.Perm (Fin 3))
    ((Units.coeHom ℚ).comp ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign))
  ⟨φ.toLinearMap, algHomMem φ⟩

/-- Evaluation of `permSignChar` on a basis term `MonoidAlgebra.single`. -/
@[simp, grind =] theorem permSignChar_single (σ : Equiv.Perm (Fin 3)) (r : ℚ) :
    permSignChar (MonoidAlgebra.single σ r) = r * (Equiv.Perm.sign σ : ℚ) := by
  simp [permSignChar, MonoidAlgebra.lift_single]

/-- Witness that `permSignChar` is a nontrivial order-2 group-like character with
`Coalgebra.counit permSignChar = 1` and `HopfAlgebra.antipode ℚ permSignChar = permSignChar`. -/
theorem permSignChar_witness :
    _root_.IsGroupLikeElem ℚ permSignChar ∧ permSignChar ≠ 1 ∧ permSignChar * permSignChar = 1 ∧
      Coalgebra.counit (R := ℚ) permSignChar = 1 ∧
      HopfAlgebra.antipode ℚ permSignChar = permSignChar := by
  have hgl : _root_.IsGroupLikeElem ℚ permSignChar :=
    (isGroupLikeElem_iff _).mpr ⟨MonoidAlgebra.lift ℚ ℚ (Equiv.Perm (Fin 3))
      ((Units.coeHom ℚ).comp ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign)),
      rfl⟩
  refine ⟨hgl, fun h ↦ ?_, monoidAlgebra_ext_single_one fun σ ↦ ?_, hgl.counit_eq_one,
      monoidAlgebra_ext_single_one fun σ ↦ ?_⟩
  · have h1 := DFunLike.congr_fun h (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1)
    rw [permSignChar_single, one_apply, MonoidAlgebra.counit_single,
      Equiv.Perm.sign_swap (by decide)] at h1; norm_num at h1
  · have hcom : Coalgebra.comul (R := ℚ) (MonoidAlgebra.single σ (1 : ℚ)) =
        MonoidAlgebra.single σ 1 ⊗ₜ[ℚ] MonoidAlgebra.single σ 1 := by simp
    rw [mul_apply, hcom, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
    change permSignChar (MonoidAlgebra.single σ 1) * permSignChar (MonoidAlgebra.single σ 1) =
      (1 : FiniteDual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) (MonoidAlgebra.single σ 1)
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp [permSignChar_single, one_apply, hsq]
  · rw [antipode_apply]
    change permSignChar (HopfAlgebra.antipode ℚ (MonoidAlgebra.single σ (1 : ℚ))) = _
    rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, permSignChar_single,
      permSignChar_single]; simp [Equiv.Perm.sign_inv]

/-- `FiniteDual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))` is not cocommutative. -/
theorem permFiniteDual_not_isCocomm :
    ¬ Coalgebra.IsCocomm ℚ (FiniteDual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) := by
  intro hcocomm
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hab : a * b ≠ b * a := by decide
  let H := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))
  let δ : FiniteDual ℚ H :=
    ⟨(Finsupp.lapply (a * b)).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap,
      (sweedlerFiniteDual_eq_top_of_finiteDimensional ℚ H).symm ▸ Submodule.mem_top⟩
  have hcomm := congrArg (fun z ↦ toDualTensor ℚ H z
    (MonoidAlgebra.single a 1 ⊗ₜ[ℚ] MonoidAlgebra.single b 1))
    (LinearMap.congr_fun hcocomm.comm_comp_comul δ)
  have hswap : ∀ w : FiniteDual ℚ H ⊗[ℚ] FiniteDual ℚ H,
      toDualTensor ℚ H (_root_.TensorProduct.comm ℚ _ _ w)
        (MonoidAlgebra.single a 1 ⊗ₜ[ℚ] MonoidAlgebra.single b 1) =
        toDualTensor ℚ H w (MonoidAlgebra.single b 1 ⊗ₜ[ℚ] MonoidAlgebra.single a 1) := by
    intro w; induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [mul_comm]
    | add _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hswap, toDualTensor_comul_apply,
    toDualTensor_comul_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one] at hcomm
  change (Finsupp.single (b * a) (1 : ℚ)) (a * b) =
    (Finsupp.single (a * b) (1 : ℚ)) (a * b) at hcomm
  simp [hab.symm] at hcomm

/-- The double finite dual of `MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` has non-commuting elements.
-/
theorem doubleFiniteDual_perm_noncomm :
    ∃ α β : FiniteDual ℚ (FiniteDual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))),
      α * β ≠ β * α := by
  let H := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))
  let ev (x : H) : FiniteDual ℚ (FiniteDual ℚ H) :=
    ⟨{ toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      (sweedlerFiniteDual_eq_top_of_finiteDimensional ℚ (FiniteDual ℚ H)).symm ▸ Submodule.mem_top⟩
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hab : a * b ≠ b * a := by decide
  refine ⟨ev (MonoidAlgebra.single a 1), ev (MonoidAlgebra.single b 1), fun h ↦ ?_⟩
  let δ : FiniteDual ℚ H :=
    ⟨(Finsupp.lapply (a * b)).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap,
      (sweedlerFiniteDual_eq_top_of_finiteDimensional ℚ H).symm ▸ Submodule.mem_top⟩
  have heq := DFunLike.congr_fun h δ
  have hev_mul : ∀ x y : H, (ev x * ev y) δ = δ (x * y) := fun x y ↦ by
    rw [mul_apply]
    have hcomp : LinearMap.mul' ℚ ℚ (_root_.TensorProduct.map (ev x).toDual (ev y).toDual
        (Coalgebra.comul (R := ℚ) δ)) =
        toDualTensor ℚ H (Coalgebra.comul (R := ℚ) δ) (x ⊗ₜ[ℚ] y) := by
      generalize Coalgebra.comul (R := ℚ) δ = z
      induction z using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [ev]
      | add _ _ h₁ h₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
    rw [hcomp, toDualTensor_comul_apply]
  rw [hev_mul, hev_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one] at heq
  change (Finsupp.single (a * b) (1 : ℚ)) (a * b) =
    (Finsupp.single (b * a) (1 : ℚ)) (a * b) at heq
  simp [hab.symm] at heq

end Witnesses

end Algebra.FiniteDual
