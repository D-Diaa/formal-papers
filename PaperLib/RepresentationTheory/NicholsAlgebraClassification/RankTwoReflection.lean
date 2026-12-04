module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoOre
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Weyl Groupoid Reflection Invariance for Rank-Two Nichols Algebras

This module establishes the reflection invariance of finite-dimensionality and the exact
bidegree-dimension transformation law for rank-two diagonal Nichols algebras under Heckenberger's
Weyl groupoid reflections `reflectBraiding 0` and `reflectBraiding 1`.

## Main declarations

- `NicholsAlgebra.finite_nicholsAlgebra_reflectBraiding_zero`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_le`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_lt`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_eq_zero_of_lt_zero`.
- `NicholsAlgebra.finite_nicholsAlgebra_reflectBraiding_one`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_reflectBraiding_one_of_le`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_eq_zero_of_lt_one`.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

section ReflectionModel

variable {K : Type*} [Field K]

/-! ### 3. Lightweight algebra wrapper, twists, skew derivations, counit, and universal morphism -/

private structure ReflAlg (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) where
  val : reflEndSubalgebra q hN₀

private theorem ReflAlg.ext {q : Matrix (Fin 2) (Fin 2) Kˣ} {N₀ : ℕ}
    {hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)}
    {a b : ReflAlg q hN₀} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private theorem ReflAlg.ext_end {q : Matrix (Fin 2) (Fin 2) Kˣ} {N₀ : ℕ}
    {hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)}
    {a b : ReflAlg q hN₀} (h : ∀ f r, a.val.1 f r = b.val.1 f r) : a = b :=
  ReflAlg.ext (Subtype.ext (LinearMap.ext fun f ↦ funext fun r ↦ h f r))

private noncomputable instance instRingReflAlg (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : Ring (ReflAlg q hN₀) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  nsmul_zero a := ReflAlg.ext_end fun f r ↦ AddMonoid.nsmul_zero (a.val.1 f r)
  nsmul_succ n a := ReflAlg.ext_end fun f r ↦ AddMonoid.nsmul_succ n (a.val.1 f r)
  zsmul_zero' a := ReflAlg.ext_end fun f r ↦ SubNegMonoid.zsmul_zero' (a.val.1 f r)
  zsmul_succ' n a := ReflAlg.ext_end fun f r ↦ SubNegMonoid.zsmul_succ' n (a.val.1 f r)
  zsmul_neg' n a := ReflAlg.ext_end fun f r ↦ SubNegMonoid.zsmul_neg' n (a.val.1 f r)
  add_assoc a b c := ReflAlg.ext_end fun f r ↦ add_assoc (a.val.1 f r) (b.val.1 f r) (c.val.1 f r)
  zero_add a := ReflAlg.ext_end fun f r ↦ zero_add (a.val.1 f r)
  add_zero a := ReflAlg.ext_end fun f r ↦ add_zero (a.val.1 f r)
  add_comm a b := ReflAlg.ext_end fun f r ↦ add_comm (a.val.1 f r) (b.val.1 f r)
  neg_add_cancel a := ReflAlg.ext_end fun f r ↦ neg_add_cancel (a.val.1 f r)
  sub_eq_add_neg a b := ReflAlg.ext_end fun f r ↦ sub_eq_add_neg (a.val.1 f r) (b.val.1 f r)
  left_distrib a b c := ReflAlg.ext (Subtype.ext (LinearMap.ext fun f ↦ map_add a.val.1 _ _))
  right_distrib _ _ _ := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  zero_mul _ := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  mul_zero a := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ map_zero a.val.1))
  mul_assoc _ _ _ := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  one_mul _ := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  mul_one _ := ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))

private noncomputable instance instModuleReflAlg (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : Module K (ReflAlg q hN₀) where
  smul r a := ⟨r • a.val⟩
  one_smul a := ReflAlg.ext_end fun f r ↦ one_smul K (a.val.1 f r)
  mul_smul s t a := ReflAlg.ext_end fun f r ↦ mul_smul s t (a.val.1 f r)
  smul_zero s := ReflAlg.ext_end fun _ _ ↦ smul_zero s
  smul_add s a b := ReflAlg.ext_end fun f r ↦ smul_add s (a.val.1 f r) (b.val.1 f r)
  add_smul s t a := ReflAlg.ext_end fun f r ↦ add_smul s t (a.val.1 f r)
  zero_smul a := ReflAlg.ext_end fun f r ↦ zero_smul K (a.val.1 f r)

private noncomputable instance instAlgebraReflAlg (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : Algebra K (ReflAlg q hN₀) :=
  Algebra.ofModule
    (fun _ _ _ ↦ ReflAlg.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl)))
    (fun r a b ↦ ReflAlg.ext
      (Subtype.ext (LinearMap.ext fun f ↦ map_smul a.val.1 r (b.val.1 f))))

private noncomputable def reflAlgToE (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    (Fin N₀ → kerRightSubalgebra (valMatrix q)) ≃ₗ[K] ReflAlg q hN₀ where
  toFun f := ⟨reflToE q hN₀ f⟩
  invFun a := (reflToE q hN₀).symm a.val
  left_inv f := (reflToE q hN₀).symm_apply_apply f
  right_inv a := ReflAlg.ext ((reflToE q hN₀).apply_symm_apply a.val)
  map_add' f g := ReflAlg.ext (map_add (reflToE q hN₀) f g)
  map_smul' r f := ReflAlg.ext (map_smul (reflToE q hN₀) r f)

private theorem reflAlgToE_symm_eq (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (a : ReflAlg q hN₀) :
    (reflAlgToE q hN₀).symm a = a.val.1 (reflEZero q N₀) :=
  reflToE_symm_eq q hN₀ a.val

private theorem reflAlgToE_symm_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    (reflAlgToE q hN₀).symm 1 = reflEZero q N₀ :=
  reflToE_symm_one q hN₀

private theorem reflAlgToE_symm_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (u v : ReflAlg q hN₀) :
    (reflAlgToE q hN₀).symm (u * v) = u.val.1 ((reflAlgToE q hN₀).symm v) :=
  reflToE_symm_mul q hN₀ u.val v.val

private noncomputable def reflAlgEmbA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) : ReflAlg q hN₀ :=
  ⟨reflEmbA q hN₀ a⟩

private noncomputable def reflAlgX0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : ReflAlg q hN₀ :=
  ⟨reflX0 q hN₀⟩

private theorem reflAlg_eq_top (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (S' : Subalgebra K (ReflAlg q hN₀))
    (hA : ∀ a, reflAlgEmbA q hN₀ a ∈ S') (hX : reflAlgX0 q hN₀ ∈ S') : S' = ⊤ := by
  let S₀ : Subalgebra K (reflEndSubalgebra q hN₀) :=
    { carrier := {u | (⟨u⟩ : ReflAlg q hN₀) ∈ S'}
      mul_mem' := fun hx hy ↦ S'.mul_mem hx hy
      one_mem' := S'.one_mem
      add_mem' := fun hx hy ↦ S'.add_mem hx hy
      zero_mem' := S'.zero_mem
      algebraMap_mem' := fun r ↦ by
        have hmem := S'.algebraMap_mem r
        have heq : algebraMap K (ReflAlg q hN₀) r = ⟨algebraMap K (reflEndSubalgebra q hN₀) r⟩ :=
          ReflAlg.ext_end fun _ _ ↦ rfl
        rwa [heq] at hmem }
  have htop : S₀ = ⊤ := reflEndSubalgebra_eq_top q hN₀ S₀ hA hX
  rw [eq_top_iff]
  intro ⟨u⟩ _
  have hu : u ∈ S₀ := by rw [htop]; trivial
  exact hu

private noncomputable def reflETau (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (lam : K) (tauA : kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q)) :
    ReflAlg q hN₀ →ₗ[K] ReflAlg q hN₀ :=
  (reflAlgToE q hN₀).toLinearMap.comp <|
    ({ toFun := fun f r ↦ lam ^ r.val • tauA (f r)
       map_add' := fun f g ↦ funext fun r ↦ by
         dsimp only [Pi.add_apply]; rw [map_add, smul_add]
       map_smul' := fun s f ↦ funext fun r ↦ by
         dsimp only [Pi.smul_apply, RingHom.id_apply]; rw [map_smul, smul_comm] } :
      (Fin N₀ → kerRightSubalgebra (valMatrix q)) →ₗ[K] _).comp
      (reflAlgToE q hN₀).symm.toLinearMap

private theorem reflETau_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (lam : K)
    (tauA : kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q)) :
    reflETau q hN₀ lam tauA 1 = 1 := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflETau, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_one]
  ext r; simp only [LinearMap.coe_mk, AddHom.coe_mk, reflEZero_apply]
  split_ifs with hr <;> simp [hr]

private theorem reflETau_embA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (lam : K)
    (tauA : kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q))
    (a : kerRightSubalgebra (valMatrix q)) :
    reflETau q hN₀ lam tauA (reflAlgEmbA q hN₀ a) = reflAlgEmbA q hN₀ (tauA a) := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflETau, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_eq]
  funext r
  change lam ^ r.val • tauA (reflEZero q N₀ r * a) = reflEZero q N₀ r * tauA a
  simp only [reflEZero_apply]; split_ifs with hr <;> simp [hr]

private theorem reflETau_X0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (lam : K)
    (tauA : kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q)) :
    reflETau q hN₀ lam tauA (reflAlgX0 q hN₀) = lam • reflAlgX0 q hN₀ := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflETau, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, map_smul, reflAlgToE_symm_eq]
  funext r
  have hX : (reflX0 q hN₀).1 (reflEZero q N₀) r = if r.val = 1 then 1 else 0 := by
    have := reflShiftT_pow_eZero q N₀ 1 r; simpa [reflX0_val] using this
  change lam ^ r.val • tauA ((reflX0 q hN₀).1 (reflEZero q N₀) r) =
    lam • (reflX0 q hN₀).1 (reflEZero q N₀) r
  rw [hX]; split_ifs with hr <;> simp [hr]

private theorem reflETau_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) (lam : K)
    (tauA : kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q))
    (hα : ∀ a, tauA (reflAlpha q a) = reflAlpha q (tauA a))
    (hδ : ∀ a, tauA (reflDelta q a) = lam • reflDelta q (tauA a))
    (u v : ReflAlg q hN₀) :
    reflETau q hN₀ lam tauA (u * v) = reflETau q hN₀ lam tauA u * reflETau q hN₀ lam tauA v := by
  let T := reflETau q hN₀ lam tauA
  let S' : Subalgebra K (ReflAlg q hN₀) :=
    { carrier := {x | ∀ y, T (x * y) = T x * T y}
      one_mem' := fun y ↦ by rw [one_mul, reflETau_one, one_mul]
      mul_mem' := fun hx hy w ↦ by rw [mul_assoc, hx, hy, hx, mul_assoc]
      zero_mem' := fun y ↦ by simp
      add_mem' := fun hx hy w ↦ by rw [add_mul, map_add, map_add, add_mul, hx, hy]
      algebraMap_mem' := fun r y ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
          reflETau_one, smul_mul_assoc, one_mul] }
  have htop : S' = ⊤ := reflAlg_eq_top q hN₀ S'
    (fun a y ↦ by
      apply (reflAlgToE q hN₀).symm.injective
      rw [show T (reflAlgEmbA q hN₀ a) = reflAlgEmbA q hN₀ (tauA a) from
        reflETau_embA q hN₀ lam tauA a]
      simp only [T, reflETau, LinearMap.comp_apply, LinearEquiv.coe_coe,
        (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
      funext r
      change lam ^ r.val • tauA ((reflAlgToE q hN₀).symm y r * a) =
        (lam ^ r.val • tauA ((reflAlgToE q hN₀).symm y r)) * tauA a
      rw [map_mul, smul_mul_assoc])
    (fun y ↦ by
      apply (reflAlgToE q hN₀).symm.injective
      rw [show T (reflAlgX0 q hN₀) = lam • reflAlgX0 q hN₀ from reflETau_X0 q hN₀ lam tauA,
        smul_mul_assoc, map_smul]
      simp only [T, reflETau, LinearMap.comp_apply, LinearEquiv.coe_coe,
        (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
      funext r
      change lam ^ r.val • tauA (reflDelta q ((reflAlgToE q hN₀).symm y r) +
        (if h : 1 ≤ r.val then reflAlpha q ((reflAlgToE q hN₀).symm y ⟨r.val - 1, by omega⟩)
        else 0)) =
        lam • (reflDelta q (lam ^ r.val • tauA ((reflAlgToE q hN₀).symm y r)) +
          (if h : 1 ≤ r.val then
            reflAlpha q
              (lam ^ (r.val - 1) • tauA ((reflAlgToE q hN₀).symm y ⟨r.val - 1, by omega⟩))
          else 0))
      rw [map_add, smul_add, map_smul, smul_add, smul_smul, hδ, smul_smul, mul_comm lam]
      congr 1
      split_ifs with h
      · rw [map_smul, smul_smul, hα, ← pow_succ', show r.val - 1 + 1 = r.val by omega]
      · simp)
  have hu : u ∈ S' := by rw [htop]; trivial
  exact hu v

private noncomputable def reflED0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    ReflAlg q hN₀ →ₗ[K] ReflAlg q hN₀ :=
  (reflAlgToE q hN₀).toLinearMap.comp <|
    ({ toFun := fun f r ↦ reflCapDelta0 q (f r) +
        if h : r.val + 1 < N₀ then
          QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (f ⟨r.val + 1, h⟩)
        else 0
       map_add' := fun f g ↦ funext fun r ↦ by
        dsimp only [Pi.add_apply]; rw [map_add]
        split_ifs
        · rw [map_add, smul_add]; abel
        · rw [add_zero, add_zero, add_zero]
       map_smul' := fun s f ↦ funext fun r ↦ by
        dsimp only [Pi.smul_apply, RingHom.id_apply]; rw [map_smul]
        split_ifs
        · rw [map_smul, smul_add, smul_comm]
        · rw [add_zero, add_zero] } :
      (Fin N₀ → kerRightSubalgebra (valMatrix q)) →ₗ[K] _).comp
      (reflAlgToE q hN₀).symm.toLinearMap

private noncomputable def reflED1 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) :
    ReflAlg q hN₀ →ₗ[K] ReflAlg q hN₀ :=
  (reflAlgToE q hN₀).toLinearMap.comp <|
    ({ toFun := fun f r ↦ reflD1A q hN₀ hadm (f r)
       map_add' := fun f g ↦ funext fun r ↦ map_add (reflD1A q hN₀ hadm) (f r) (g r)
       map_smul' := fun s f ↦ funext fun r ↦ map_smul (reflD1A q hN₀ hadm) s (f r) } :
      (Fin N₀ → kerRightSubalgebra (valMatrix q)) →ₗ[K] _).comp
      (reflAlgToE q hN₀).symm.toLinearMap

private theorem reflED0_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : reflED0 q hN₀ 1 = 0 := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_one, map_zero]
  funext r
  change reflCapDelta0 q (reflEZero q N₀ r) + (if h : r.val + 1 < N₀ then
    QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (reflEZero q N₀ ⟨r.val + 1, h⟩)
    else 0) = 0
  have h1 : reflCapDelta0 q (reflEZero q N₀ r) = 0 := by
    simp only [reflEZero_apply]; split_ifs <;> simp [reflCapDelta0_one]
  rw [h1, zero_add]
  split_ifs with h
  · simp [reflEZero_apply]
  · rfl

private theorem reflED0_embA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) :
    reflED0 q hN₀ (reflAlgEmbA q hN₀ a) = reflAlgEmbA q hN₀ (reflCapDelta0 q a) := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_eq]
  funext r
  change reflCapDelta0 q (reflEZero q N₀ r * a) + (if h : r.val + 1 < N₀ then
    QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (reflEZero q N₀ ⟨r.val + 1, h⟩ * a)
    else 0) = reflEZero q N₀ r * reflCapDelta0 q a
  have h2 : (if h : r.val + 1 < N₀ then
      QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
        reflTau0A q (reflEZero q N₀ ⟨r.val + 1, h⟩ * a) else 0) = 0 := by
    split_ifs with h
    · simp [reflEZero_apply]
    · rfl
  rw [h2, add_zero]
  simp only [reflEZero_apply]; split_ifs <;> simp

private theorem reflED0_X0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    reflED0 q hN₀ (reflAlgX0 q hN₀) = 1 := by
  have hge2 : 2 ≤ N₀ := two_le_of_quantumTruncOrder_eq_coe hN₀
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_eq]
  funext r
  have hX : ∀ s : Fin N₀, (reflX0 q hN₀).1 (reflEZero q N₀) s = if s.val = 1 then 1 else 0 :=
    fun s ↦ by have := reflShiftT_pow_eZero q N₀ 1 s; simpa [reflX0_val] using this
  change reflCapDelta0 q ((reflX0 q hN₀).1 (reflEZero q N₀) r) + (if h : r.val + 1 < N₀ then
    QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
      reflTau0A q ((reflX0 q hN₀).1 (reflEZero q N₀) ⟨r.val + 1, h⟩) else 0) = reflEZero q N₀ r
  rw [hX r]
  have h0 : reflCapDelta0 q (if r.val = 1 then 1 else 0) = 0 := by
    split_ifs <;> simp [reflCapDelta0_one]
  rw [h0, zero_add]
  by_cases hr0 : r.val = 0
  · have h1lt : 1 < N₀ := by omega
    simp only [hr0, zero_add, h1lt, ↓reduceDIte, hX ⟨1, h1lt⟩, ↓reduceIte, map_one,
      QAnalogue.qInt_one_right, one_smul, reflEZero_apply]
  · simp only [reflEZero_apply, hr0, ↓reduceIte]
    split_ifs with h
    · rw [hX ⟨r.val + 1, h⟩]
      simp only [show r.val + 1 ≠ 1 by omega, ↓reduceIte, map_zero, smul_zero]
    · rfl

private theorem reflED_mul_of_gen (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (D T : ReflAlg q hN₀ →ₗ[K] ReflAlg q hN₀)
    (hD1 : D 1 = 0) (hT1 : T 1 = 1) (hTmul : ∀ u v, T (u * v) = T u * T v)
    (hA : ∀ a v,
      D (reflAlgEmbA q hN₀ a * v) = D (reflAlgEmbA q hN₀ a) * v + T (reflAlgEmbA q hN₀ a) * D v)
    (hX : ∀ v, D (reflAlgX0 q hN₀ * v) = D (reflAlgX0 q hN₀) * v + T (reflAlgX0 q hN₀) * D v)
    (u v : ReflAlg q hN₀) : D (u * v) = D u * v + T u * D v := by
  let S' : Subalgebra K (ReflAlg q hN₀) :=
    { carrier := {x | ∀ y, D (x * y) = D x * y + T x * D y}
      one_mem' := fun y ↦ by rw [one_mul, hD1, zero_mul, zero_add, hT1, one_mul]
      mul_mem' := fun hx hy w ↦ by
        rw [mul_assoc, hx, hy, hx, hTmul, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc,
          add_assoc]
      zero_mem' := fun y ↦ by simp
      add_mem' := fun hx hy w ↦ by
        rw [add_mul, map_add, map_add, map_add, add_mul, add_mul, hx, hy]; abel
      algebraMap_mem' := fun r y ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, map_smul,
          hD1, hT1, smul_zero, zero_mul, zero_add, smul_mul_assoc, one_mul] }
  have htop : S' = ⊤ := reflAlg_eq_top q hN₀ S' hA hX
  have hu : u ∈ S' := by rw [htop]; trivial
  exact hu v

private theorem reflED0_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (u v : ReflAlg q hN₀) :
    reflED0 q hN₀ (u * v) =
      reflED0 q hN₀ u * v + reflETau q hN₀ (valMatrix q 0 0) (reflTau0A q) u * reflED0 q hN₀ v := by
  have hq00_int : QAnalogue.qInt (valMatrix q 0 0) N₀ = 0 :=
    ((quantumTruncOrder_eq_coe_iff (v := valMatrix q 0 0) (n := N₀)).mp hN₀).2.1
  refine reflED_mul_of_gen q hN₀ (reflED0 q hN₀) (reflETau q hN₀ (valMatrix q 0 0) (reflTau0A q))
    (reflED0_one q hN₀) (reflETau_one q hN₀ _ _)
    (reflETau_mul q hN₀ _ _ (reflTau0_reflAlpha q) (reflTau0_reflDelta q)) ?_ ?_ u v
  · intro a y
    apply (reflAlgToE q hN₀).symm.injective
    rw [reflED0_embA, reflETau_embA, map_add]
    simp only [reflED0, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
    funext r
    change reflCapDelta0 q ((reflAlgToE q hN₀).symm y r * a) + (if h : r.val + 1 < N₀ then
      QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
        reflTau0A q ((reflAlgToE q hN₀).symm y ⟨r.val + 1, h⟩ * a) else 0) =
      (reflAlgToE q hN₀).symm y r * reflCapDelta0 q a +
      (reflCapDelta0 q ((reflAlgToE q hN₀).symm y r) + (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
          reflTau0A q ((reflAlgToE q hN₀).symm y ⟨r.val + 1, h⟩) else 0)) * reflTau0A q a
    rw [reflCapDelta0_mul, add_mul]
    split_ifs with h
    · rw [map_mul, smul_mul_assoc]; abel
    · rw [zero_mul, add_zero, add_zero]; abel
  · intro y
    apply (reflAlgToE q hN₀).symm.injective
    rw [reflED0_X0, one_mul, reflETau_X0, smul_mul_assoc, map_add, map_smul]
    simp only [reflED0, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
    funext r
    set f := (reflAlgToE q hN₀).symm y
    change reflCapDelta0 q (reflDelta q (f r) +
        (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0)) +
      (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
          reflTau0A q (reflDelta q (f ⟨r.val + 1, h⟩) +
            (if h1 : 1 ≤ r.val + 1 then reflAlpha q (f ⟨r.val + 1 - 1, by omega⟩) else 0))
      else 0) =
      f r + valMatrix q 0 0 • (reflDelta q (reflCapDelta0 q (f r) + (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (f ⟨r.val + 1, h⟩) else 0)) +
        (if h1 : 1 ≤ r.val then
          reflAlpha q (reflCapDelta0 q (f ⟨r.val - 1, by omega⟩) + (if h2 : r.val - 1 + 1 < N₀ then
            QAnalogue.qInt (valMatrix q 0 0) (r.val - 1 + 1) •
              reflTau0A q (f ⟨r.val - 1 + 1, h2⟩) else 0))
        else 0))
    have hLHS_mid : (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
          reflTau0A q (reflDelta q (f ⟨r.val + 1, h⟩) +
            (if h1 : 1 ≤ r.val + 1 then reflAlpha q (f ⟨r.val + 1 - 1, by omega⟩) else 0))
        else 0) =
      (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
          reflTau0A q (reflDelta q (f ⟨r.val + 1, h⟩)) else 0) +
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (reflAlpha q (f r)) := by
      by_cases h : r.val + 1 < N₀
      · simp only [h, ↓reduceDIte, show 1 ≤ r.val + 1 by omega, Nat.add_sub_cancel,
          Fin.eta, map_add, smul_add]
      · have hreq : r.val + 1 = N₀ := by omega
        rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
          hreq, hq00_int, zero_smul, add_zero]
    have hRHS_mid : (if h1 : 1 ≤ r.val then
        reflAlpha q (reflCapDelta0 q (f ⟨r.val - 1, by omega⟩) + (if h2 : r.val - 1 + 1 < N₀ then
          QAnalogue.qInt (valMatrix q 0 0) (r.val - 1 + 1) •
            reflTau0A q (f ⟨r.val - 1 + 1, h2⟩) else 0))
        else 0) =
      (if h1 : 1 ≤ r.val then reflAlpha q (reflCapDelta0 q (f ⟨r.val - 1, by omega⟩)) else 0) +
        QAnalogue.qInt (valMatrix q 0 0) r.val • reflAlpha q (reflTau0A q (f r)) := by
      by_cases h1 : 1 ≤ r.val
      · have hlt : r.val - 1 + 1 < N₀ := by omega
        have hreq : r.val - 1 + 1 = r.val := by omega
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1),
          dite_eq_left_of_eq_true (eq_true hlt), map_add, map_smul]
        congr 2
        · rw [hreq]
        · exact congrArg (fun x ↦ reflAlpha q (reflTau0A q (f x))) (Fin.ext hreq)
      · have hr0 : r.val = 0 := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1),
          hr0, QAnalogue.qInt_zero, zero_smul, add_zero]
    rw [map_add, hLHS_mid, map_add, hRHS_mid, smul_add, smul_add, smul_add]
    have hprev : reflCapDelta0 q (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩)
        else 0) = valMatrix q 0 0 • (if h : 1 ≤ r.val then
          reflAlpha q (reflCapDelta0 q (f ⟨r.val - 1, by omega⟩)) else 0) := by
      split_ifs with h
      · exact reflCapDelta0_reflAlpha q _
      · rw [map_zero, smul_zero]
    have hnext : (if h : r.val + 1 < N₀ then
        QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) •
          reflTau0A q (reflDelta q (f ⟨r.val + 1, h⟩)) else 0) =
        valMatrix q 0 0 • reflDelta q (if h : r.val + 1 < N₀ then
          QAnalogue.qInt (valMatrix q 0 0) (r.val + 1) • reflTau0A q (f ⟨r.val + 1, h⟩)
        else 0) := by
      split_ifs with h
      · rw [map_smul, smul_smul, reflTau0_reflDelta, smul_smul, mul_comm (valMatrix q 0 0)]
      · rw [map_zero, smul_zero]
    rw [hprev, hnext, reflTau0_reflAlpha, smul_smul, QAnalogue.qInt_succ', add_smul, one_smul]
    have hcomm := eq_add_of_sub_eq (reflCapDelta0_reflDelta_comm q (f r))
    rw [hcomm, reflTau0_reflAlpha]
    abel

private theorem reflED1_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) : reflED1 q hN₀ hadm 1 = 0 := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_one, map_zero]
  funext r; change reflD1A q hN₀ hadm (reflEZero q N₀ r) = 0
  simp only [reflEZero_apply]; split_ifs <;> simp [reflD1A_one]

private theorem reflED1_embA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) (a : kerRightSubalgebra (valMatrix q)) :
    reflED1 q hN₀ hadm (reflAlgEmbA q hN₀ a) = reflAlgEmbA q hN₀ (reflD1A q hN₀ hadm a) := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_eq]
  funext r
  change reflD1A q hN₀ hadm (reflEZero q N₀ r * a) = reflEZero q N₀ r * reflD1A q hN₀ hadm a
  simp only [reflEZero_apply]; split_ifs <;> simp

private theorem reflED1_X0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) : reflED1 q hN₀ hadm (reflAlgX0 q hN₀) = 0 := by
  apply (reflAlgToE q hN₀).symm.injective
  simp only [reflED1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (reflAlgToE q hN₀).symm_apply_apply, map_zero, reflAlgToE_symm_eq]
  funext r
  have hX : (reflX0 q hN₀).1 (reflEZero q N₀) r = if r.val = 1 then 1 else 0 := by
    have := reflShiftT_pow_eZero q N₀ 1 r; simpa [reflX0_val] using this
  change reflD1A q hN₀ hadm ((reflX0 q hN₀).1 (reflEZero q N₀) r) = 0
  rw [hX]; split_ifs <;> simp [reflD1A_one]

private theorem reflED1_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) (u v : ReflAlg q hN₀) :
    reflED1 q hN₀ hadm (u * v) =
      reflED1 q hN₀ hadm u * v +
        reflETau q hN₀ (reflQ'' q 0 1) (reflTau1A q) u * reflED1 q hN₀ hadm v := by
  refine reflED_mul_of_gen q hN₀ (reflED1 q hN₀ hadm)
    (reflETau q hN₀ (reflQ'' q 0 1) (reflTau1A q)) (reflED1_one q hN₀ hadm)
    (reflETau_one q hN₀ _ _)
    (reflETau_mul q hN₀ _ _ (reflTau1_reflAlpha q) (reflTau1_reflDelta q)) ?_ ?_ u v
  · intro a y
    apply (reflAlgToE q hN₀).symm.injective
    rw [reflED1_embA, reflETau_embA, map_add]
    simp only [reflED1, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
    funext r
    change reflD1A q hN₀ hadm ((reflAlgToE q hN₀).symm y r * a) =
      (reflAlgToE q hN₀).symm y r * reflD1A q hN₀ hadm a +
        reflD1A q hN₀ hadm ((reflAlgToE q hN₀).symm y r) * reflTau1A q a
    rw [reflD1A_mul, add_comm]
  · intro y
    apply (reflAlgToE q hN₀).symm.injective
    rw [reflED1_X0, zero_mul, zero_add, reflETau_X0, smul_mul_assoc, map_smul]
    simp only [reflED1, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (reflAlgToE q hN₀).symm_apply_apply, reflAlgToE_symm_mul]
    funext r
    change reflD1A q hN₀ hadm (reflDelta q ((reflAlgToE q hN₀).symm y r) +
      (if h : 1 ≤ r.val then reflAlpha q ((reflAlgToE q hN₀).symm y ⟨r.val - 1, by omega⟩)
      else 0)) =
      reflQ'' q 0 1 • (reflDelta q (reflD1A q hN₀ hadm ((reflAlgToE q hN₀).symm y r)) +
        (if h : 1 ≤ r.val then
          reflAlpha q (reflD1A q hN₀ hadm ((reflAlgToE q hN₀).symm y ⟨r.val - 1, by omega⟩))
        else 0))
    rw [map_add, reflD1A_reflDelta, smul_add]
    congr 1
    split_ifs with h
    · exact reflD1A_reflAlpha q hN₀ hadm _
    · rw [map_zero, smul_zero]

private noncomputable def reflCounit (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    ReflAlg q hN₀ →ₗ[K] K :=
  have hpos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  (counit (valMatrix q)).toLinearMap.comp ((kerRightSubalgebra (valMatrix q)).val.toLinearMap.comp
    ((LinearMap.proj ⟨0, hpos⟩).comp (reflAlgToE q hN₀).symm.toLinearMap))

private theorem reflCounit_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : reflCounit q hN₀ 1 = 1 := by
  simp [reflCounit, reflAlgToE_symm_one, reflEZero_apply]

private theorem reflCounit_embA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) :
    reflCounit q hN₀ (reflAlgEmbA q hN₀ a) = counit (valMatrix q) a.1 := by
  have hpos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  change counit (valMatrix q) ((reflAlgToE q hN₀).symm (reflAlgEmbA q hN₀ a) ⟨0, hpos⟩).1 = _
  rw [reflAlgToE_symm_eq]; simp [reflAlgEmbA, reflEmbA_val, reflMulLeftA_apply, reflEZero_apply]

private theorem reflCounit_X0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    reflCounit q hN₀ (reflAlgX0 q hN₀) = 0 := by
  have hpos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  change counit (valMatrix q) ((reflAlgToE q hN₀).symm (reflAlgX0 q hN₀) ⟨0, hpos⟩).1 = 0
  rw [reflAlgToE_symm_eq]
  have h0 := reflShiftT_pow_eZero q N₀ 1 ⟨0, hpos⟩
  change counit (valMatrix q) (reflShiftT q N₀ (reflEZero q N₀) ⟨0, hpos⟩).1 = 0
  simp only [pow_one, Nat.zero_ne_one, ↓reduceIte] at h0
  rw [h0]; exact map_zero _

private theorem reflCounit_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (u v : ReflAlg q hN₀) :
    reflCounit q hN₀ (u * v) = reflCounit q hN₀ u * reflCounit q hN₀ v := by
  have hpos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  let S' : Subalgebra K (ReflAlg q hN₀) :=
    { carrier := {x | ∀ y, reflCounit q hN₀ (x * y) = reflCounit q hN₀ x * reflCounit q hN₀ y}
      one_mem' := fun y ↦ by rw [one_mul, reflCounit_one, one_mul]
      mul_mem' := fun hx hy w ↦ by rw [mul_assoc, hx, hy, hx, mul_assoc]
      zero_mem' := fun y ↦ by simp
      add_mem' := fun hx hy w ↦ by rw [add_mul, map_add, map_add, add_mul, hx, hy]
      algebraMap_mem' := fun r y ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
          reflCounit_one, smul_eq_mul, smul_eq_mul, mul_one] }
  have htop : S' = ⊤ := reflAlg_eq_top q hN₀ S'
    (fun a y ↦ by
      rw [reflCounit_embA]
      change counit (valMatrix q)
        ((reflAlgToE q hN₀).symm (reflAlgEmbA q hN₀ a * y) ⟨0, hpos⟩).1 = _
      rw [reflAlgToE_symm_mul]
      change counit (valMatrix q) (((reflAlgToE q hN₀).symm y ⟨0, hpos⟩).1 * a.1) = _
      rw [map_mul, mul_comm]; rfl)
    (fun y ↦ by
      rw [reflCounit_X0, zero_mul]
      change counit (valMatrix q)
        ((reflAlgToE q hN₀).symm (reflAlgX0 q hN₀ * y) ⟨0, hpos⟩).1 = 0
      rw [reflAlgToE_symm_mul]
      change counit (valMatrix q) (reflShiftT q N₀ ((reflAlgToE q hN₀).symm y) ⟨0, hpos⟩).1 = 0
      change counit (valMatrix q) (reflDelta q ((reflAlgToE q hN₀).symm y ⟨0, hpos⟩) +
        if h : 1 ≤ (0 : ℕ) then reflAlpha q ((reflAlgToE q hN₀).symm y ⟨0 - 1, by omega⟩)
        else 0).1 = 0
      simp only [show ¬ 1 ≤ (0 : ℕ) by omega, ↓reduceDIte, add_zero]
      exact counit_reflDelta q _)
  have hu : u ∈ S' := by rw [htop]; trivial
  exact hu v

private noncomputable def reflPsi (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    FreeAlgebra K (Fin 2) →ₐ[K] ReflAlg q hN₀ :=
  FreeAlgebra.lift K fun a : Fin 2 ↦
    if a = 0 then reflAlgX0 q hN₀ else reflAlgEmbA q hN₀ (reflZm q)

private theorem reflPsi_ker_le_rad (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) {u : FreeAlgebra K (Fin 2)}
    (hu : reflPsi q hN₀ u = 0) : u ∈ nicholsRadical (reflQ'' q) := by
  have hcol : ∀ (j : Fin 2) (v : FreeAlgebra K (Fin 2)),
      reflPsi q hN₀ (colTwist (reflQ'' q) j v) =
        (if j = 0 then reflETau q hN₀ (valMatrix q 0 0) (reflTau0A q)
         else reflETau q hN₀ (reflQ'' q 0 1) (reflTau1A q)) (reflPsi q hN₀ v) := fun j v ↦ by
    induction v using FreeAlgebra.induction with
    | grade0 r =>
      simp only [Algebra.algebraMap_eq_smul_one, map_smul]
      split_ifs <;> simp [reflETau_one]
    | grade1 a =>
      simp only [colTwist_ι, map_smul, reflPsi, FreeAlgebra.lift_ι_apply]
      rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp [reflQ''_00, reflETau_X0]
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, reflETau_embA, reflTau0_zm]
        apply ReflAlg.ext_end; intro f r
        change reflQ'' q 1 0 • (f r * reflZm q) = f r * (reflQ'' q 1 0 • reflZm q)
        rw [mul_smul_comm]
      · simp [show (1 : Fin 2) ≠ 0 by decide, reflETau_X0]
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, reflETau_embA, reflTau1_zm]
        apply ReflAlg.ext_end; intro f r
        change reflQ'' q 1 1 • (f r * reflZm q) = f r * (reflQ'' q 1 1 • reflZm q)
        rw [mul_smul_comm]
    | mul v₁ v₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, map_mul, ih₁, ih₂]
      split_ifs
      · exact (reflETau_mul q hN₀ _ _ (reflTau0_reflAlpha q) (reflTau0_reflDelta q) _ _).symm
      · exact (reflETau_mul q hN₀ _ _ (reflTau1_reflAlpha q) (reflTau1_reflDelta q) _ _).symm
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]; split_ifs <;> simp [map_add]
  have hderiv : ∀ (j : Fin 2) (v : FreeAlgebra K (Fin 2)),
      reflPsi q hN₀ (skewDeriv (reflQ'' q) j v) =
        (if j = 0 then reflED0 q hN₀ else reflED1 q hN₀ hadm) (reflPsi q hN₀ v) := fun j v ↦ by
    induction v using FreeAlgebra.induction with
    | grade0 r =>
      rw [skewDeriv_algebraMap, map_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      split_ifs <;> simp [reflED0_one, reflED1_one]
    | grade1 a =>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp [reflPsi, skewDeriv_ι_self, reflED0_X0]
      · simp only [↓reduceIte, reflPsi, FreeAlgebra.lift_ι_apply, show (1 : Fin 2) ≠ 0 by decide,
          skewDeriv_ι_of_ne _ (by decide : (1 : Fin 2) ≠ 0), map_zero, reflED0_embA,
          reflCapDelta0_zm q hadm]
        apply ReflAlg.ext_end; intro f r
        change 0 = f r * 0; rw [mul_zero]
      · simp [reflPsi, show (1 : Fin 2) ≠ 0 by decide,
          skewDeriv_ι_of_ne _ (by decide : (0 : Fin 2) ≠ 1), reflED1_X0]
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, reflPsi, FreeAlgebra.lift_ι_apply,
          skewDeriv_ι_self, map_one, reflED1_embA, reflD1A_zm]
        apply ReflAlg.ext_end; intro f r
        change f r = f r * 1; rw [mul_one]
    | mul v₁ v₂ ih₁ ih₂ =>
      rw [skewDeriv_mul, map_add, map_mul, map_mul, map_mul, ih₁, ih₂, hcol]
      split_ifs <;> simp [reflED0_mul, reflED1_mul]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]; split_ifs <;> simp [map_add]
  have hcounit : ∀ v : FreeAlgebra K (Fin 2),
      reflCounit q hN₀ (reflPsi q hN₀ v) = FreeAlgebra.algebraMapInv v := fun v ↦ by
    induction v using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, reflCounit_one, smul_eq_mul,
        mul_one, AlgHom.commutes]; rfl
    | grade1 a =>
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp [reflPsi, reflCounit_X0]
      · simp [reflPsi, show (1 : Fin 2) ≠ 0 by decide, reflCounit_embA, counit_reflZm]
    | mul v₁ v₂ ih₁ ih₂ => rw [map_mul, reflCounit_mul, ih₁, ih₂, map_mul]
    | add v₁ v₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  have hiter : ∀ (w : List (Fin 2)) (v : FreeAlgebra K (Fin 2)),
      reflPsi q hN₀ v = 0 → reflPsi q hN₀ (iteratedSkewDeriv (reflQ'' q) w v) = 0 := fun w ↦ by
    induction w with
    | nil => intro v hv; exact hv
    | cons j rest ih =>
      intro v hv
      rw [iteratedSkewDeriv_cons_apply, hderiv, ih v hv]
      split_ifs <;> simp
  intro w
  rw [← hcounit, hiter w u hu, map_zero]


/-! ### 4. Bidegree pieces, finrank upper bound, and finiteness transfer -/

private noncomputable def reflPiece (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ a b : ℕ) (r : Fin N₀) :
    Submodule K (kerRightSubalgebra (valMatrix q)) :=
  if a ≤ rootStringLen (valMatrix q) 0 1 * b + r.val then
    kerRightBideg (valMatrix q) (rootStringLen (valMatrix q) 0 1 * b + r.val - a, b)
  else ⊥

private noncomputable def reflBideg (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ a b : ℕ) :
    Submodule K (Fin N₀ → kerRightSubalgebra (valMatrix q)) :=
  Submodule.pi Set.univ (reflPiece q N₀ a b)

private theorem reflPsi_mem_reflBideg (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) {a b : ℕ}
    {u : FreeAlgebra K (Fin 2)} (hu : u ∈ freeBidegSubmodule K (a, b)) :
    (reflAlgToE q hN₀).symm (reflPsi q hN₀ u) ∈ reflBideg q N₀ a b := by
  have hshift : ∀ (p s : ℕ) (f : Fin N₀ → kerRightSubalgebra (valMatrix q)),
      f ∈ reflBideg q N₀ p s → reflShiftT q N₀ f ∈ reflBideg q N₀ (p + 1) s := fun p s f hf r _ ↦ by
    have hfr : f r ∈ reflPiece q N₀ p s r := hf r trivial
    change reflDelta q (f r) + (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩)
      else 0) ∈ reflPiece q N₀ (p + 1) s r
    by_cases ha1 : p + 1 ≤ rootStringLen (valMatrix q) 0 1 * s + r.val
    · simp only [reflPiece, ha1, ↓reduceIte]
      have ha : p ≤ rootStringLen (valMatrix q) 0 1 * s + r.val := by omega
      simp only [reflPiece, ha, ↓reduceIte, mem_kerRightBideg_iff] at hfr
      refine Submodule.add_mem _ ?_ ?_
      · rw [mem_kerRightBideg_iff]
        change nicholsDiagTwist (valMatrix q) _ (nicholsSkewDeriv (valMatrix q) 0 (f r).1) ∈ _
        refine nicholsDiagTwist_mem_bidegSubmodule (valMatrix q) _ ?_
        have hfr' : (f r).1 ∈ nicholsBidegSubmodule (valMatrix q)
            ((rootStringLen (valMatrix q) 0 1 * s + r.val - (p + 1)) + 1, s) := by
          rwa [show rootStringLen (valMatrix q) 0 1 * s + r.val - (p + 1) + 1 =
            rootStringLen (valMatrix q) 0 1 * s + r.val - p by omega]
        obtain ⟨w, hw, hmk⟩ := mem_nicholsBidegSubmodule_iff.mp hfr'
        rw [← hmk, nicholsSkewDeriv_mk]
        exact mk_mem_nicholsBidegSubmodule (valMatrix q)
          (skewDeriv_zero_mem_freeBidegSubmodule (valMatrix q) hw)
      · split_ifs with hr1
        · have hprev : f ⟨r.val - 1, by omega⟩ ∈ reflPiece q N₀ p s ⟨r.val - 1, by omega⟩ :=
            hf ⟨r.val - 1, by omega⟩ trivial
          have hap : p ≤ rootStringLen (valMatrix q) 0 1 * s + (r.val - 1) := by omega
          simp only [reflPiece, hap, ↓reduceIte, mem_kerRightBideg_iff] at hprev
          rw [mem_kerRightBideg_iff]
          change nicholsDiagTwist (valMatrix q) _ (f ⟨r.val - 1, by omega⟩).1 ∈ _
          rw [show rootStringLen (valMatrix q) 0 1 * s + (r.val - 1) - p =
            rootStringLen (valMatrix q) 0 1 * s + r.val - (p + 1) by omega] at hprev
          exact nicholsDiagTwist_mem_bidegSubmodule (valMatrix q) _ hprev
        · exact Submodule.zero_mem _
    · simp only [reflPiece, ha1, ↓reduceIte, Submodule.mem_bot]
      have hd0 : reflDelta q (f r) = 0 := by
        by_cases ha : p ≤ rootStringLen (valMatrix q) 0 1 * s + r.val
        · have heq0 : rootStringLen (valMatrix q) 0 1 * s + r.val - p = 0 := by omega
          simp only [reflPiece, ha, heq0, ↓reduceIte, mem_kerRightBideg_iff] at hfr
          obtain ⟨w, hw, hmk⟩ := mem_nicholsBidegSubmodule_iff.mp hfr
          ext
          change nicholsDiagTwist (valMatrix q) _ (nicholsSkewDeriv (valMatrix q) 0 (f r).1) = 0
          rw [← hmk, nicholsSkewDeriv_mk,
            skewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero (valMatrix q) hw,
            map_zero, map_zero]
        · simp only [reflPiece, ha, ↓reduceIte, Submodule.mem_bot] at hfr
          rw [hfr, map_zero]
      rw [hd0, zero_add]
      split_ifs with hr1
      · have hprev : f ⟨r.val - 1, by omega⟩ ∈ reflPiece q N₀ p s ⟨r.val - 1, by omega⟩ :=
          hf ⟨r.val - 1, by omega⟩ trivial
        have hap : ¬ p ≤ rootStringLen (valMatrix q) 0 1 * s + (r.val - 1) := by omega
        simp only [reflPiece, hap, ↓reduceIte, Submodule.mem_bot] at hprev
        rw [hprev, map_zero]
      · rfl
  have hmulZ : ∀ (p s : ℕ) (f : Fin N₀ → kerRightSubalgebra (valMatrix q)),
      f ∈ reflBideg q N₀ p s →
        reflMulLeftA q N₀ (reflZm q) f ∈ reflBideg q N₀ p (s + 1) := fun p s f hf r _ ↦ by
    have hfr : f r ∈ reflPiece q N₀ p s r := hf r trivial
    change f r * reflZm q ∈ reflPiece q N₀ p (s + 1) r
    by_cases hab1 : p ≤ rootStringLen (valMatrix q) 0 1 * (s + 1) + r.val
    · simp only [reflPiece, hab1, ↓reduceIte]
      by_cases hab : p ≤ rootStringLen (valMatrix q) 0 1 * s + r.val
      · simp only [reflPiece, hab, ↓reduceIte, mem_kerRightBideg_iff] at hfr
        rw [mem_kerRightBideg_iff]
        have hmul := mul_mem_nicholsBidegSubmodule (valMatrix q) hfr
          (nicholsRootVector_mem_bidegSubmodule (valMatrix q) (rootStringLen (valMatrix q) 0 1))
        have hadd : rootStringLen (valMatrix q) 0 1 * s + r.val - p +
            rootStringLen (valMatrix q) 0 1 =
            rootStringLen (valMatrix q) 0 1 * (s + 1) + r.val - p := by
          rw [Nat.mul_succ]; omega
        rwa [Prod.mk_add_mk, hadd] at hmul
      · simp only [reflPiece, hab, ↓reduceIte, Submodule.mem_bot] at hfr
        rw [hfr, zero_mul]
        exact Submodule.zero_mem _
    · have hab : ¬ p ≤ rootStringLen (valMatrix q) 0 1 * s + r.val := by
        have hle : rootStringLen (valMatrix q) 0 1 * s ≤
            rootStringLen (valMatrix q) 0 1 * (s + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      simp only [reflPiece, hab, ↓reduceIte, Submodule.mem_bot] at hfr
      simp only [reflPiece, hab1, ↓reduceIte, Submodule.mem_bot, hfr, zero_mul]
  have hbasis : ∀ l : List (Fin 2),
      (reflAlgToE q hN₀).symm
          (reflPsi q hN₀ (FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList l))) ∈
        reflBideg q N₀ (l.count 0) (l.count 1) := fun l ↦ by
    induction l with
    | nil =>
      have h1 : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList []) = 1 := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [h1, map_one, reflAlgToE_symm_one]
      intro r _
      change reflEZero q N₀ r ∈
        reflPiece q N₀ (([] : List (Fin 2)).count 0) (([] : List (Fin 2)).count 1) r
      simp only [List.count_nil, mul_zero, zero_add, Nat.zero_le, reflPiece, ↓reduceIte,
        Nat.sub_zero, reflEZero_apply]
      split_ifs with hr
      · rw [hr, mem_kerRightBideg_iff]; exact one_mem_nicholsBidegSubmodule (valMatrix q)
      · exact Submodule.zero_mem _
    | cons t l ih =>
      have hmul : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (t :: l)) =
          FreeAlgebra.ι K t * FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList l) := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [hmul, map_mul, reflAlgToE_symm_mul]
      rcases fin2_eq_zero_or_one t with rfl | rfl
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true, Nat.add_zero,
          reflPsi, FreeAlgebra.lift_ι_apply, reflAlgX0, reflX0_val]
        exact hshift _ _ _ ih
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, Nat.add_zero,
          reflPsi, FreeAlgebra.lift_ι_apply, show (1 : Fin 2) ≠ 0 by decide,
          reflAlgEmbA, reflEmbA_val]
        exact hmulZ _ _ _ ih
  rw [freeBideg_repr_sum u, map_sum, map_sum]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = (a, b) := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hw) (hu w hne)
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hb := hbasis w.toList
  rwa [show w.toList.count 0 = a from congrArg Prod.fst hwd,
    show w.toList.count 1 = b from congrArg Prod.snd hwd] at hb

private theorem reflBideg_finite_and_finrank (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ) :
    Module.Finite K (nicholsBidegSubmodule (reflQ'' q) (a, b)) ∧
      Module.finrank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) ≤
        ∑ r : Fin N₀, if a ≤ rootStringLen (valMatrix q) 0 1 * b + r.val then
          Module.finrank K
            (kerRightBideg (valMatrix q) (rootStringLen (valMatrix q) 0 1 * b + r.val - a, b))
        else 0 := by
  have hfin_piece : ∀ r : Fin N₀, Module.Finite K (reflPiece q N₀ a b r) := fun r ↦
    Module.rank_lt_aleph0_iff.mp <|
      lt_of_le_of_lt
        (((kerRightSubalgebra (valMatrix q)).val.toLinearMap.comp
            (reflPiece q N₀ a b r).subtype).rank_le_of_injective
          (Subtype.val_injective.comp Subtype.val_injective))
        (Module.rank_lt_aleph0 K (NicholsAlgebra (valMatrix q)))
  let ePi : ((r : Fin N₀) → reflPiece q N₀ a b r) ≃ₗ[K] reflBideg q N₀ a b :=
    LinearEquiv.ofBijective
      ({ toFun := fun g ↦ ⟨fun r ↦ (g r).1, fun r _ ↦ (g r).2⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        ((r : Fin N₀) → reflPiece q N₀ a b r) →ₗ[K] reflBideg q N₀ a b)
      ⟨fun _ _ h ↦ funext fun r ↦ Subtype.ext (congrFun (congrArg Subtype.val h) r),
       fun ⟨f, hf⟩ ↦ ⟨fun r ↦ ⟨f r, hf r trivial⟩, rfl⟩⟩
  have hfin_refl : Module.Finite K (reflBideg q N₀ a b) :=
    (Module.Finite.equiv_iff ePi).mp (Module.Finite.pi_iff.mpr hfin_piece)
  let φ : freeBidegSubmodule K (a, b) →ₗ[K] reflBideg q N₀ a b :=
    ((reflAlgToE q hN₀).symm.toLinearMap.comp
        ((reflPsi q hN₀).toLinearMap.domRestrict (freeBidegSubmodule K (a, b)))).codRestrict
      (reflBideg q N₀ a b) fun u ↦ reflPsi_mem_reflBideg q hN₀ u.2
  have hker_zero : ∀ u : freeBidegSubmodule K (a, b), φ u = 0 → mk (reflQ'' q) u.1 = 0 := by
    intro u hu
    have hψ0 : reflPsi q hN₀ u.1 = 0 := (reflAlgToE q hN₀).symm.injective (by
      rw [map_zero]; exact congrArg Subtype.val hu)
    exact mk_eq_zero_iff.mpr (reflPsi_ker_le_rad q hN₀ hadm hψ0)
  let liftMap : LinearMap.range φ →ₗ[K] nicholsBidegSubmodule (reflQ'' q) (a, b) :=
    { toFun := fun y ↦ ⟨mk (reflQ'' q) y.2.choose.1, mk_mem_nicholsBidegSubmodule _ y.2.choose.2⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        have hdiff : φ (y₁.2.choose + y₂.2.choose - (y₁ + y₂).2.choose) = 0 := by
          rw [map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec, (y₁ + y₂).2.choose_spec]
          exact sub_self _
        have h0 : mk (reflQ'' q) (y₁.2.choose.1 + y₂.2.choose.1 - (y₁ + y₂).2.choose.1) = 0 :=
          hker_zero _ hdiff
        rw [map_sub, map_add] at h0
        exact (sub_eq_zero.mp h0).symm
      map_smul' := fun c y ↦ Subtype.ext <| by
        have hdiff : φ (c • y.2.choose - (c • y).2.choose) = 0 := by
          rw [map_sub, map_smul, y.2.choose_spec, (c • y).2.choose_spec]
          exact sub_self _
        have h0 : mk (reflQ'' q) (c • y.2.choose.1 - (c • y).2.choose.1) = 0 :=
          hker_zero _ hdiff
        rw [map_sub, map_smul] at h0
        exact (sub_eq_zero.mp h0).symm }
  have hsurj : Function.Surjective liftMap := fun ⟨x, hx⟩ ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
    refine ⟨⟨φ ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩, Subtype.ext ?_⟩
    have hdiff : φ (⟨φ ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩ : LinearMap.range φ).2.choose = φ ⟨u, hu⟩ :=
      (⟨φ ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩ : LinearMap.range φ).2.choose_spec
    have h0 : mk (reflQ'' q)
        ((⟨φ ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩ : LinearMap.range φ).2.choose.1 - u) = 0 :=
      hker_zero ((⟨φ ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩ : LinearMap.range φ).2.choose - ⟨u, hu⟩)
        (by rw [map_sub, hdiff, sub_self])
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hfin_range : Module.Finite K (LinearMap.range φ) :=
    Module.rank_lt_aleph0_iff.mp <|
      lt_of_le_of_lt ((LinearMap.range φ).subtype.rank_le_of_injective Subtype.val_injective)
        (Module.rank_lt_aleph0_iff.mpr hfin_refl)
  have hfin_Q'' : Module.Finite K (nicholsBidegSubmodule (reflQ'' q) (a, b)) :=
    Module.Finite.of_surjective (hM := hfin_range) liftMap hsurj
  have hle1 : Module.finrank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) ≤
      Module.finrank K (LinearMap.range φ) :=
    Module.finrank_le_finrank_of_rank_le_rank
      (LinearMap.lift_rank_le_of_surjective liftMap hsurj)
      (Module.rank_lt_aleph0_iff.mpr hfin_range)
  have hle2 : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (reflBideg q N₀ a b) :=
    Module.finrank_le_finrank_of_rank_le_rank
      (Cardinal.lift_le.mpr
        ((LinearMap.range φ).subtype.rank_le_of_injective Subtype.val_injective))
      (Module.rank_lt_aleph0_iff.mpr hfin_refl)
  have hfinrank_refl : Module.finrank K (reflBideg q N₀ a b) =
      ∑ r : Fin N₀, if a ≤ rootStringLen (valMatrix q) 0 1 * b + r.val then
        Module.finrank K
          (kerRightBideg (valMatrix q) (rootStringLen (valMatrix q) 0 1 * b + r.val - a, b))
      else 0 := by
    rw [← ePi.finrank_eq,
      @Module.finrank_pi_fintype K _ _ (Fin N₀) _ (fun r ↦ reflPiece q N₀ a b r) _ _
        (fun _ ↦ inferInstance) hfin_piece]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : a ≤ rootStringLen (valMatrix q) 0 1 * b + r.val
    · have hsub : reflPiece q N₀ a b r =
          kerRightBideg (valMatrix q) (rootStringLen (valMatrix q) 0 1 * b + r.val - a, b) := by
        simp only [reflPiece, hr, ↓reduceIte]
      rw [hsub]; simp only [hr, ↓reduceIte]
    · have hsub : reflPiece q N₀ a b r = ⊥ := by simp only [reflPiece, hr, ↓reduceIte]
      rw [hsub, finrank_bot]; simp only [hr, ↓reduceIte]
  exact ⟨hfin_Q'', (le_trans hle1 hle2).trans hfinrank_refl.le⟩

private theorem reflection_zero_upper_bound (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    let m := rootStringLen (valMatrix q) 0 1
    Module.Finite K (NicholsAlgebra (valMatrix (reflQ' q))) ∧
      (∀ a b : ℕ, a ≤ N₀ - 1 + m * b →
        Module.finrank K (nicholsBidegSubmodule (valMatrix (reflQ' q)) (a, b)) ≤
          Module.finrank K (nicholsBidegSubmodule (valMatrix q) (N₀ - 1 + m * b - a, b))) ∧
      (∀ a b : ℕ, N₀ - 1 + m * b < a →
        Module.finrank K (nicholsBidegSubmodule (valMatrix (reflQ' q)) (a, b)) = 0) := by
  intro m
  have hsum_le : ∀ a b : ℕ, a ≤ N₀ - 1 + m * b →
      (∑ r : Fin N₀, if a ≤ m * b + r.val then
          Module.finrank K (kerRightBideg (valMatrix q) (m * b + r.val - a, b)) else 0) =
        Module.finrank K (nicholsBidegSubmodule (valMatrix q) (N₀ - 1 + m * b - a, b)) :=
    fun a b hab ↦ by
      rw [finrank_nicholsBidegSubmodule_eq_sum_kerRightBideg (valMatrix q) hN₀]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
      have hrev : (Fin.revPerm r).val = N₀ - 1 - r.val := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [hrev]
      have hiff : a ≤ m * b + r.val ↔ N₀ - 1 - r.val ≤ N₀ - 1 + m * b - a := by omega
      by_cases hr : a ≤ m * b + r.val
      · have hr' : N₀ - 1 - r.val ≤ N₀ - 1 + m * b - a := hiff.mp hr
        simp only [hr, hr', ↓reduceIte]
        rw [show N₀ - 1 + m * b - a - (N₀ - 1 - r.val) = m * b + r.val - a by omega]
      · have hr' : ¬ N₀ - 1 - r.val ≤ N₀ - 1 + m * b - a := fun h ↦ hr (hiff.mpr h)
        simp only [hr, hr', ↓reduceIte]
  have hsum_gt : ∀ a b : ℕ, N₀ - 1 + m * b < a →
      (∑ r : Fin N₀, if a ≤ m * b + r.val then
          Module.finrank K (kerRightBideg (valMatrix q) (m * b + r.val - a, b)) else 0) = 0 :=
    fun a b hab ↦ Finset.sum_eq_zero fun r _ ↦ by
      have hnot : ¬ a ≤ m * b + r.val := by omega
      simp only [hnot, ↓reduceIte]
  have hbound_le : ∀ a b : ℕ, a ≤ N₀ - 1 + m * b →
      Module.finrank K (nicholsBidegSubmodule (valMatrix (reflQ' q)) (a, b)) ≤
        Module.finrank K (nicholsBidegSubmodule (valMatrix q) (N₀ - 1 + m * b - a, b)) :=
    fun a b hab ↦ by
      rw [← finrank_nicholsBidegSubmodule_transpose (valMatrix (reflQ' q)) (a, b),
        ← hsum_le a b hab]
      exact (reflBideg_finite_and_finrank q hN₀ hadm a b).2
  have hbound_gt : ∀ a b : ℕ, N₀ - 1 + m * b < a →
      Module.finrank K (nicholsBidegSubmodule (valMatrix (reflQ' q)) (a, b)) = 0 :=
    fun a b hab ↦ by
      rw [← finrank_nicholsBidegSubmodule_transpose (valMatrix (reflQ' q)) (a, b)]
      exact Nat.le_zero.mp
        ((reflBideg_finite_and_finrank q hN₀ hadm a b).2.trans (hsum_gt a b hab).le)
  have hfin_Q'' : Module.Finite K (NicholsAlgebra (reflQ'' q)) := by
    obtain ⟨S, hS⟩ := (finite_bidegSupport_of_finite (valMatrix q)).exists_finset_coe
    let M : ℕ := S.sup (fun d ↦ d.1 + d.2)
    let box : Finset (ℕ × ℕ) := Finset.Iic (N₀ - 1 + m * M) ×ˢ Finset.Iic M
    have hvanish : ∀ d : ℕ × ℕ, d ∉ box → nicholsBidegSubmodule (reflQ'' q) d = ⊥ := by
      rintro ⟨a, b⟩ hd
      have hbd := reflBideg_finite_and_finrank q hN₀ hadm a b
      have hzero_rank : Module.finrank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) = 0 := by
        by_cases hle : a ≤ N₀ - 1 + m * b
        · have hd_gt : M < b := by
            by_contra hle2
            apply hd
            rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
            exact ⟨by have : m * b ≤ m * M := Nat.mul_le_mul_left m (by omega); omega, by omega⟩
          have hbot_orig : nicholsBidegSubmodule (valMatrix q) (N₀ - 1 + m * b - a, b) = ⊥ := by
            by_contra hne
            have hmemS : (N₀ - 1 + m * b - a, b) ∈ S := by
              rw [← Finset.mem_coe, hS]; exact hne
            have hleM : (N₀ - 1 + m * b - a) + b ≤ M :=
              Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hmemS
            omega
          have hle_orig := hbd.2.trans (hsum_le a b hle).le
          rw [hbot_orig, finrank_bot] at hle_orig
          exact Nat.le_zero.mp hle_orig
        · exact Nat.le_zero.mp (hbd.2.trans (hsum_gt a b (by omega)).le)
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      let vx : nicholsBidegSubmodule (reflQ'' q) (a, b) := ⟨x, hx⟩
      have hinj : Function.Injective (LinearMap.toSpanSingleton K _ vx) := fun r₁ r₂ hab ↦ by
        have hval : r₁ • x = r₂ • x := congrArg Subtype.val hab
        have hsub : (r₁ - r₂) • x + r₂ • x = r₂ • x := by
          rw [← add_smul, sub_add_cancel, hval]
        have hsub0 : (r₁ - r₂) • x = 0 := add_right_cancel (hsub.trans (zero_add _).symm)
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hx0)
      have h1 : (1 : Cardinal) ≤ Module.rank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) := by
        simpa only [Module.rank_self] using
          (LinearMap.toSpanSingleton K _ vx).rank_le_of_injective hinj
      have hlt_aleph : Module.rank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) <
          Cardinal.aleph0 := by
        obtain ⟨n, f, hf⟩ :=
          @Module.Finite.exists_fin K (nicholsBidegSubmodule (reflQ'' q) (a, b)) _ _ _ hbd.1
        have hg : Function.Surjective (Fintype.linearCombination K f) :=
          LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination]; exact hf)
        have hle_n : Module.rank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) ≤
            Module.rank K (Fin n → K) := by
          simpa only [Cardinal.lift_id] using LinearMap.lift_rank_le_of_surjective _ hg
        exact lt_of_le_of_lt hle_n (Module.rank_lt_aleph0 K (Fin n → K))
      have h1' : 1 ≤ Module.finrank K (nicholsBidegSubmodule (reflQ'' q) (a, b)) := by
        have := Cardinal.toNat_le_toNat h1 hlt_aleph
        simpa [Module.finrank] using this
      omega
    have hfin_box : ∀ d : box, Module.Finite K (nicholsBidegSubmodule (reflQ'' q) d.1) := fun d ↦
      (reflBideg_finite_and_finrank q hN₀ hadm d.1.1 d.1.2).1
    let sumMap : ((d : box) → nicholsBidegSubmodule (reflQ'' q) d.1) →ₗ[K]
        NicholsAlgebra (reflQ'' q) :=
      { toFun := fun f ↦ ∑ d : box, (f d).1
        map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by simp [Finset.smul_sum] }
    have hsurj : Function.Surjective sumMap := fun x ↦ by
      obtain ⟨s, hs⟩ := sum_nicholsBidegProj_eq_self (reflQ'' q) x
      refine ⟨fun d ↦ ⟨nicholsBidegProj (reflQ'' q) d.1 x,
        nicholsBidegProj_mem (reflQ'' q) d.1 x⟩, ?_⟩
      change (∑ d : box, nicholsBidegProj (reflQ'' q) d.1 x) = x
      have hbox_eq : (∑ d : box, nicholsBidegProj (reflQ'' q) d.1 x) =
          ∑ d ∈ box, nicholsBidegProj (reflQ'' q) d x :=
        Finset.sum_attach box (fun d ↦ nicholsBidegProj (reflQ'' q) d x)
      have hbox_union : (∑ d ∈ box, nicholsBidegProj (reflQ'' q) d x) =
          ∑ d ∈ box ∪ s, nicholsBidegProj (reflQ'' q) d x :=
        Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
          (fun d hd ↦ by
            have hdb : d ∉ box := (Finset.mem_sdiff.mp hd).2
            have hmem := nicholsBidegProj_mem (reflQ'' q) d x
            rw [hvanish d hdb, Submodule.mem_bot] at hmem; exact hmem)
          (fun _ _ ↦ rfl)
      have hs_union : (∑ d ∈ s, nicholsBidegProj (reflQ'' q) d x) =
          ∑ d ∈ box ∪ s, nicholsBidegProj (reflQ'' q) d x :=
        Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
          (fun d hd ↦ by
            have hds : d ∉ s := (Finset.mem_sdiff.mp hd).2
            rw [← hs, map_sum]
            exact Finset.sum_eq_zero fun d' hd' ↦
              nicholsBidegProj_eq_zero_of_mem_ne (reflQ'' q)
                (show d ≠ d' from fun h ↦ hds (h ▸ hd'))
                (nicholsBidegProj_mem (reflQ'' q) d' x))
          (fun _ _ ↦ rfl)
      exact hbox_eq.trans (hbox_union.trans (hs_union.symm.trans hs))
    exact Module.Finite.of_surjective (hM := Module.Finite.pi_iff.mpr hfin_box) sumMap hsurj
  have htr : (reflQ'' q)ᵀ = valMatrix (reflQ' q) := by
    rw [reflQ''_def, Matrix.transpose_transpose]
  have hfin_q' : Module.Finite K (NicholsAlgebra (valMatrix (reflQ' q))) := by
    rw [← htr]
    exact @finite_nicholsAlgebra_transpose (Fin 2) K _ (reflQ'' q) hfin_Q''
  exact ⟨hfin_q', hbound_le, hbound_gt⟩

end ReflectionModel

/-! ### 5. Exact reflection invariance at vertices `0` and `1` -/

section ReflectionInvariance

variable {K : Type*} [Field K]

/-- Heckenberger's reflection at vertex `0` preserves finite-dimensionality of rank-`2` diagonal
Nichols algebras. -/
theorem finite_nicholsAlgebra_reflectBraiding_zero (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    Module.Finite K (NicholsAlgebra (valMatrix
      (reflectBraiding 0
        (fun i : Fin 2 ↦ if i = 0 then 2 else -(rootStringLen (valMatrix q) 0 1 : ℤ)) q))) := by
  have hlt : quantumTruncOrder (valMatrix q 0 0) < ⊤ :=
    quantumTruncOrder_zero_lt_top_of_finite (valMatrix q)
  obtain ⟨N₀, hN₀⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
  have hadm : IsAdmissibleAt (valMatrix q) 0 1 := isAdmissibleAt_zero_one_of_finite (valMatrix q)
  exact (reflection_zero_upper_bound q hN₀.symm hadm).1

/-- Exact bidegree-dimension law for reflection at vertex `0` in the support range
`a ≤ N₀ - 1 + m * b`. -/
theorem finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_le (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {N₀ : ℕ} (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : a ≤ N₀ - 1 + rootStringLen (valMatrix q) 0 1 * b) :
    let m := rootStringLen (valMatrix q) 0 1
    let c : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else -(m : ℤ)
    Module.finrank K (nicholsBidegSubmodule (valMatrix (reflectBraiding 0 c q)) (a, b)) =
      Module.finrank K (nicholsBidegSubmodule (valMatrix q) (N₀ - 1 + m * b - a, b)) := by
  intro m c
  have hab' : a ≤ N₀ - 1 + m * b := hab
  have hadm : IsAdmissibleAt (valMatrix q) 0 1 := isAdmissibleAt_zero_one_of_finite (valMatrix q)
  have hfwd := reflection_zero_upper_bound q hN₀ hadm
  set q' := reflQ' q
  have hc0 : reflRow q 0 = 2 := rfl
  have hc1 : reflRow q 1 = braidedCartanInt (valMatrix q) 0 1 := by
    rw [braidedCartanInt_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]; rfl
  have hN₀' : quantumTruncOrder (valMatrix q' 0 0) = (N₀ : ℕ∞) := by
    have : valMatrix q' 0 0 = valMatrix q 0 0 := by
      change ((reflectBraiding 0 (reflRow q) q 0 0 : Kˣ) : K) = (q 0 0 : K)
      rw [reflectBraiding_self_self hc0]
    rw [this, hN₀]
  have hadm' : IsAdmissibleAt (valMatrix q') 0 1 := isAdmissibleAt_reflectBraiding hadm hc0 hc1
  have hm' : rootStringLen (valMatrix q') 0 1 = m := rootStringLen_reflectBraiding hadm hc0 hc1
  have hbwd := @reflection_zero_upper_bound K _ q' N₀ hN₀' hadm' hfwd.1
  have hinv : reflQ' q' = q := by
    have hc_eq : reflRow q' = reflRow q := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hm', m]
    change reflectBraiding 0 (reflRow q') (reflectBraiding 0 (reflRow q) q) = q
    rw [hc_eq]
    exact reflectBraiding_reflectBraiding hc0 q
  refine le_antisymm (hfwd.2.1 a b hab') ?_
  have hback := hbwd.2.1 (N₀ - 1 + m * b - a) b (by rw [hm']; omega)
  rw [hinv, hm', show N₀ - 1 + m * b - (N₀ - 1 + m * b - a) = a by omega] at hback
  exact hback

/-- Vanishing of bidegree components above the reflected upper boundary `N₀ - 1 + m * b < a`. -/
theorem finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_lt (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {N₀ : ℕ} (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : N₀ - 1 + rootStringLen (valMatrix q) 0 1 * b < a) :
    let m := rootStringLen (valMatrix q) 0 1
    let c : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else -(m : ℤ)
    Module.finrank K (nicholsBidegSubmodule (valMatrix (reflectBraiding 0 c q)) (a, b)) = 0 := by
  intro m c
  have hadm : IsAdmissibleAt (valMatrix q) 0 1 := isAdmissibleAt_zero_one_of_finite (valMatrix q)
  exact (reflection_zero_upper_bound q hN₀ hadm).2.2 a b hab

/-- Vanishing of bidegree components of `B(q)` itself when `N₀ - 1 + m * b < a`. -/
theorem finrank_nicholsBidegSubmodule_eq_zero_of_lt_zero (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {N₀ : ℕ} (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : N₀ - 1 + rootStringLen (valMatrix q) 0 1 * b < a) :
    Module.finrank K (nicholsBidegSubmodule (valMatrix q) (a, b)) = 0 := by
  set m := rootStringLen (valMatrix q) 0 1
  set q' := reflQ' q
  have hadm : IsAdmissibleAt (valMatrix q) 0 1 := isAdmissibleAt_zero_one_of_finite (valMatrix q)
  have hc0 : reflRow q 0 = 2 := rfl
  have hc1 : reflRow q 1 = braidedCartanInt (valMatrix q) 0 1 := by
    rw [braidedCartanInt_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]; rfl
  have hfin' : Module.Finite K (NicholsAlgebra (valMatrix q')) :=
    finite_nicholsAlgebra_reflectBraiding_zero q
  have hN₀' : quantumTruncOrder (valMatrix q' 0 0) = (N₀ : ℕ∞) := by
    have : valMatrix q' 0 0 = valMatrix q 0 0 := by
      change ((reflectBraiding 0 (reflRow q) q 0 0 : Kˣ) : K) = (q 0 0 : K)
      rw [reflectBraiding_self_self hc0]
    rw [this, hN₀]
  have hm' : rootStringLen (valMatrix q') 0 1 = m := rootStringLen_reflectBraiding hadm hc0 hc1
  have hzero := @finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_lt K _ q' N₀ hN₀' hfin' a b
    (by rwa [hm'])
  dsimp only at hzero
  have hc_eq :
      (fun i : Fin 2 ↦ if i = 0 then 2 else -(rootStringLen (valMatrix q') 0 1 : ℤ)) =
        reflRow q := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hm', m]
  dsimp only [q'] at hzero hc_eq
  have hmat : reflectBraiding 0
      (fun i : Fin 2 ↦ if i = 0 then 2 else -(rootStringLen (valMatrix (reflQ' q)) 0 1 : ℤ))
      (reflQ' q) = q := by
    rw [hc_eq, reflQ'_def, reflectBraiding_reflectBraiding hc0]
  have hcongr : ∀ {A B : Matrix (Fin 2) (Fin 2) Kˣ}, A = B →
      Module.finrank K (nicholsBidegSubmodule (valMatrix A) (a, b)) =
        Module.finrank K (nicholsBidegSubmodule (valMatrix B) (a, b)) := by
    rintro _ _ rfl; rfl
  exact (hcongr hmat).symm.trans hzero

theorem serreFactor_swapBraiding (q : Matrix (Fin 2) (Fin 2) K) (s : ℕ) :
    serreFactor (swapBraiding q) 0 1 s = serreFactor q 1 0 s := by
  simp [serreFactor_def, mutualBraiding_def, swapBraiding_apply, mul_comm]

theorem isAdmissibleAt_swapBraiding_iff (q : Matrix (Fin 2) (Fin 2) K) :
    IsAdmissibleAt (swapBraiding q) 0 1 ↔ IsAdmissibleAt q 1 0 := by
  simp [serreFactor_swapBraiding]

theorem rootStringLen_swapBraiding (q : Matrix (Fin 2) (Fin 2) K) :
    rootStringLen (swapBraiding q) 0 1 = rootStringLen q 1 0 := by
  by_cases hadm : IsAdmissibleAt q 1 0
  · refine (rootStringLen_eq_of_serreFactor_eq_zero (by decide : (0 : Fin 2) ≠ 1) ?_ ?_).2
    · rw [serreFactor_swapBraiding]
      exact serreFactor_rootStringLen_eq_zero (by decide : (1 : Fin 2) ≠ 0) hadm
    · intro s hs
      rw [serreFactor_swapBraiding]
      exact serreFactor_ne_zero_of_lt_rootStringLen hs
  · have hadm' : ¬ IsAdmissibleAt (swapBraiding q) 0 1 :=
      fun h ↦ hadm ((isAdmissibleAt_swapBraiding_iff q).mp h)
    rw [rootStringLen_of_not_isAdmissibleAt hadm, rootStringLen_of_not_isAdmissibleAt hadm']

theorem swapBraiding_reflectBraiding_one (q : Matrix (Fin 2) (Fin 2) Kˣ) (c : Fin 2 → ℤ) :
    swapBraiding (reflectBraiding 1 c q) =
      reflectBraiding 0 (fun i ↦ c (Equiv.swap 0 1 i)) (swapBraiding q) := by
  ext i j
  simp [swapBraiding_apply, reflectBraiding_apply]

/-- Heckenberger's reflection at vertex `1` preserves finite-dimensionality of rank-`2` diagonal
Nichols algebras. -/
theorem finite_nicholsAlgebra_reflectBraiding_one (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    Module.Finite K (NicholsAlgebra (valMatrix
      (reflectBraiding 1
        (fun i : Fin 2 ↦ if i = 1 then 2 else -(rootStringLen (valMatrix q) 1 0 : ℤ)) q))) := by
  have hfin_sw : Module.Finite K (NicholsAlgebra (valMatrix (swapBraiding q))) := by
    rw [valMatrix_swapBraiding]
    exact finite_nicholsAlgebra_swapBraiding (valMatrix q)
  have hfin_r := @finite_nicholsAlgebra_reflectBraiding_zero K _ (swapBraiding q) hfin_sw
  have hm : rootStringLen (valMatrix (swapBraiding q)) 0 1 = rootStringLen (valMatrix q) 1 0 := by
    rw [valMatrix_swapBraiding, rootStringLen_swapBraiding]
  have heq : swapBraiding (reflectBraiding 1
      (fun i : Fin 2 ↦ if i = 1 then 2 else -(rootStringLen (valMatrix q) 1 0 : ℤ)) q) =
      reflectBraiding 0
        (fun i : Fin 2 ↦
          if i = 0 then 2 else -(rootStringLen (valMatrix (swapBraiding q)) 0 1 : ℤ))
        (swapBraiding q) := by
    rw [swapBraiding_reflectBraiding_one]
    congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hm]
  rw [← heq, valMatrix_swapBraiding] at hfin_r
  have hback := @finite_nicholsAlgebra_swapBraiding K _ _ hfin_r
  have hsw2 : swapBraiding (swapBraiding (valMatrix (reflectBraiding 1
      (fun i : Fin 2 ↦ if i = 1 then 2 else -(rootStringLen (valMatrix q) 1 0 : ℤ)) q))) =
      valMatrix (reflectBraiding 1
        (fun i : Fin 2 ↦ if i = 1 then 2 else -(rootStringLen (valMatrix q) 1 0 : ℤ)) q) := by
    ext i j; simp [swapBraiding_apply]
  rw [hsw2] at hback
  exact hback

/-- Exact bidegree-dimension law for reflection at vertex `1` in the support range
`b ≤ N₁ - 1 + m₁ * a`. -/
theorem finrank_nicholsBidegSubmodule_reflectBraiding_one_of_le (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {N₁ : ℕ} (hN₁ : quantumTruncOrder (valMatrix q 1 1) = (N₁ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : b ≤ N₁ - 1 + rootStringLen (valMatrix q) 1 0 * a) :
    let m₁ := rootStringLen (valMatrix q) 1 0
    let c₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 2 else -(m₁ : ℤ)
    Module.finrank K (nicholsBidegSubmodule (valMatrix (reflectBraiding 1 c₁ q)) (a, b)) =
      Module.finrank K (nicholsBidegSubmodule (valMatrix q) (a, N₁ - 1 + m₁ * a - b)) := by
  intro m₁ c₁
  have hfin_sw : Module.Finite K (NicholsAlgebra (valMatrix (swapBraiding q))) := by
    rw [valMatrix_swapBraiding]
    exact finite_nicholsAlgebra_swapBraiding (valMatrix q)
  have hm : rootStringLen (valMatrix (swapBraiding q)) 0 1 = m₁ := by
    rw [valMatrix_swapBraiding, rootStringLen_swapBraiding]
  have hN₁' : quantumTruncOrder (valMatrix (swapBraiding q) 0 0) = (N₁ : ℕ∞) := by
    simpa [valMatrix_swapBraiding, swapBraiding_apply] using hN₁
  have hzero := @finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_le K _ (swapBraiding q) N₁
    hN₁' hfin_sw b a (by rwa [hm])
  dsimp only at hzero
  have heq : swapBraiding (reflectBraiding 1 c₁ q) =
      reflectBraiding 0
        (fun i : Fin 2 ↦
          if i = 0 then 2 else -(rootStringLen (valMatrix (swapBraiding q)) 0 1 : ℤ))
        (swapBraiding q) := by
    rw [swapBraiding_reflectBraiding_one]
    congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [c₁, hm]
  rw [← heq, valMatrix_swapBraiding, valMatrix_swapBraiding,
    finrank_nicholsBidegSubmodule_swapBraiding, finrank_nicholsBidegSubmodule_swapBraiding,
    rootStringLen_swapBraiding] at hzero
  exact hzero

/-- Vanishing of bidegree components of `B(q)` itself when `N₁ - 1 + m₁ * a < b`. -/
theorem finrank_nicholsBidegSubmodule_eq_zero_of_lt_one (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {N₁ : ℕ} (hN₁ : quantumTruncOrder (valMatrix q 1 1) = (N₁ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : N₁ - 1 + rootStringLen (valMatrix q) 1 0 * a < b) :
    Module.finrank K (nicholsBidegSubmodule (valMatrix q) (a, b)) = 0 := by
  have hfin_sw : Module.Finite K (NicholsAlgebra (valMatrix (swapBraiding q))) := by
    rw [valMatrix_swapBraiding]
    exact finite_nicholsAlgebra_swapBraiding (valMatrix q)
  have hm : rootStringLen (valMatrix (swapBraiding q)) 0 1 = rootStringLen (valMatrix q) 1 0 := by
    rw [valMatrix_swapBraiding, rootStringLen_swapBraiding]
  have hN₁' : quantumTruncOrder (valMatrix (swapBraiding q) 0 0) = (N₁ : ℕ∞) := by
    simpa [valMatrix_swapBraiding, swapBraiding_apply] using hN₁
  have hzero := @finrank_nicholsBidegSubmodule_eq_zero_of_lt_zero K _ (swapBraiding q) N₁ hN₁'
    hfin_sw b a (by rwa [hm])
  rw [valMatrix_swapBraiding, finrank_nicholsBidegSubmodule_swapBraiding] at hzero
  exact hzero

end ReflectionInvariance

end NicholsAlgebra
