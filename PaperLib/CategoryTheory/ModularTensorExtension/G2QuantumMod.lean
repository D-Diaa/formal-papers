module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumDual

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Finite-Basis Weight Modules for $U_v(\mathfrak{g}_2)$

This module develops finite-dimensional weight modules `G2WeightMod F v` for Lusztig's quantum
group $U_v(\mathfrak{g}_2)$ over a field `F` with parameter `v : Fˣ`:

- Basis-indexed linear map combinators (`kronMap`, `swapLin`, `assocLin`, `diagEnd`).
- Weight modules `G2WeightMod F v` equipped with weight-graded finite basis `ι`, raising/lowering
  operators `actE` / `actF` satisfying
  `[E_i, F_j] = δ_{ij} (K_i - K_i⁻¹) / (v^{d_i} - v^{-d_i})` and annihilating `g2Rad v ν`.
- Module homomorphisms `G2ModHom` preserving weights and commuting with `actE`, `actF`, `opKDeg`,
  `evalE`, and `evalF`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section LinearCombinators

variable {F : Type*} [Field F]

/-- Basis extensionality for linear maps between finite-basis vector spaces. -/
lemma linMap_ext_single {ι κ : Type*} [Finite ι] [DecidableEq ι]
    {f g : (ι → F) →ₗ[F] (κ → F)}
    (h : ∀ a : ι, ∀ b : κ, f (Pi.single a 1) b = g (Pi.single a 1) b) : f = g := by
  cases nonempty_fintype ι
  refine LinearMap.ext fun x ↦ funext fun b ↦ ?_
  have hx : x = ∑ a : ι, x a • Pi.single a (1 : F) := by
    funext a; simp [Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ by rw [h a b]

lemma linMap_comp_sum {α U V W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W]
    (s : Finset α) (f : V →ₗ[F] W) (g : α → U →ₗ[F] V) :
    f ∘ₗ (∑ a ∈ s, g a) = ∑ a ∈ s, f ∘ₗ g a := by
  ext x; simp [LinearMap.sum_apply, map_sum]

lemma linMap_sum_comp {α U V W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W]
    (s : Finset α) (f : α → V →ₗ[F] W) (g : U →ₗ[F] V) :
    (∑ a ∈ s, f a) ∘ₗ g = ∑ a ∈ s, f a ∘ₗ g := by
  ext x; simp [LinearMap.sum_apply]

/-- Kronecker product of linear maps between finite-basis spaces. -/
def kronMap {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    (ι × κ → F) →ₗ[F] (ι' × κ' → F) where
  toFun x p := ∑ a : ι, ∑ b : κ, f (Pi.single a 1) p.1 * g (Pi.single b 1) p.2 * x (a, b)
  map_add' x y := by
    funext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma kronMap_single {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F))
    (a : ι) (b : κ) (p : ι' × κ') :
    kronMap f g (Pi.single (a, b) 1) p = f (Pi.single a 1) p.1 * g (Pi.single b 1) p.2 := by
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma kronMap_apply_mul {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F))
    (u : ι → F) (w : κ → F) (p : ι' × κ') :
    kronMap f g (fun q ↦ u q.1 * w q.2) p = f u p.1 * g w p.2 := by
  have hu : u = ∑ a : ι, u a • Pi.single a (1 : F) := by funext a; simp [Pi.single_apply]
  have hw : w = ∑ b : κ, w b • Pi.single b (1 : F) := by funext b; simp [Pi.single_apply]
  conv_rhs => rw [hu, hw, map_sum, map_sum]
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

@[simp] lemma kronMap_id {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    kronMap (LinearMap.id : (ι → F) →ₗ[F] (ι → F))
      (LinearMap.id : (κ → F) →ₗ[F] (κ → F)) = LinearMap.id := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  rw [kronMap_single]
  simp only [LinearMap.id_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]

lemma kronMap_comp {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (f₂ : (ι₂ → F) →ₗ[F] (ι₃ → F)) (g₂ : (κ₂ → F) →ₗ[F] (κ₃ → F))
    (f₁ : (ι₁ → F) →ₗ[F] (ι₂ → F)) (g₁ : (κ₁ → F) →ₗ[F] (κ₂ → F)) :
    kronMap f₂ g₂ ∘ₗ kronMap f₁ g₁ = kronMap (f₂ ∘ₗ f₁) (g₂ ∘ₗ g₁) := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨c, d⟩
  simp only [LinearMap.comp_apply, kronMap_single]
  have hf1 : kronMap f₁ g₁ (Pi.single (a, b) 1) =
      fun q ↦ f₁ (Pi.single a 1) q.1 * g₁ (Pi.single b 1) q.2 := by
    funext q; exact kronMap_single f₁ g₁ a b q
  rw [hf1, kronMap_apply_mul]

@[simp] lemma kronMap_zero_left {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap (0 : (ι → F) →ₗ[F] (ι' → F)) g = 0 := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single]

@[simp] lemma kronMap_zero_right {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) :
    kronMap f (0 : (κ → F) →ₗ[F] (κ' → F)) = 0 := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single]

lemma kronMap_add_left {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f₁ f₂ : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap (f₁ + f₂) g = kronMap f₁ g + kronMap f₂ g := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single, add_mul]

lemma kronMap_add_right {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g₁ g₂ : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap f (g₁ + g₂) = kronMap f g₁ + kronMap f g₂ := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single, mul_add]

lemma kronMap_sub_left {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f₁ f₂ : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap (f₁ - f₂) g = kronMap f₁ g - kronMap f₂ g := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single, sub_mul]

lemma kronMap_sub_right {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g₁ g₂ : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap f (g₁ - g₂) = kronMap f g₁ - kronMap f g₂ := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single, mul_sub]

lemma kronMap_smul_left {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : F) (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap (c • f) g = c • kronMap f g := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single, mul_assoc]

lemma kronMap_smul_right {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : F) (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap f (c • g) = c • kronMap f g := by
  apply linMap_ext_single; intro ⟨a, b⟩ p; simp [kronMap_single]; ring

lemma kronMap_sum_left {α ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : Finset α) (f : α → (ι → F) →ₗ[F] (ι' → F))
    (g : (κ → F) →ₗ[F] (κ' → F)) :
    kronMap (∑ a ∈ s, f a) g = ∑ a ∈ s, kronMap (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kronMap_add_left, ih, Finset.sum_insert ha]

lemma kronMap_sum_right {α ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : Finset α) (f : (ι → F) →ₗ[F] (ι' → F))
    (g : α → (κ → F) →ₗ[F] (κ' → F)) :
    kronMap f (∑ a ∈ s, g a) = ∑ a ∈ s, kronMap f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kronMap_add_right, ih, Finset.sum_insert ha]

/-- Coordinate swap linear map `(ι × κ → F) →ₗ[F] (κ × ι → F)`. -/
def swapLin {ι κ : Type*} : (ι × κ → F) →ₗ[F] (κ × ι → F) where
  toFun x p := x (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma swapLin_apply {ι κ : Type*} (x : ι × κ → F) (p : κ × ι) :
    swapLin (F := F) x p = x (p.2, p.1) := rfl

lemma swapLin_single {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (a : ι) (b : κ) :
    swapLin (F := F) (Pi.single (a, b) (1 : F)) = Pi.single (b, a) 1 := by
  funext ⟨b', a'⟩
  simp only [swapLin_apply, Pi.single_apply, Prod.mk.injEq, and_comm]

@[simp] lemma swapLin_comp_swapLin {ι κ : Type*} :
    (swapLin (F := F) (ι := κ) (κ := ι)) ∘ₗ swapLin = LinearMap.id := by
  ext x p; rfl

lemma swapLin_comp_kronMap {ι ι' κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F)) :
    swapLin ∘ₗ kronMap f g = kronMap g f ∘ₗ swapLin := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨b', a'⟩
  simp only [LinearMap.comp_apply, swapLin_apply, swapLin_single, kronMap_single]
  ring

/-- Associator linear map `((ι × κ) × τ → F) →ₗ[F] (ι × (κ × τ) → F)`. -/
def assocLin {ι κ τ : Type*} : ((ι × κ) × τ → F) →ₗ[F] (ι × (κ × τ) → F) where
  toFun x p := x ((p.1, p.2.1), p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse associator linear map `(ι × (κ × τ) → F) →ₗ[F] ((ι × κ) × τ → F)`. -/
def assocLinInv {ι κ τ : Type*} :
    (ι × (κ × τ) → F) →ₗ[F] ((ι × κ) × τ → F) where
  toFun x p := x (p.1.1, (p.1.2, p.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma assocLin_apply {ι κ τ : Type*}
    (x : (ι × κ) × τ → F) (p : ι × (κ × τ)) :
    assocLin (F := F) x p = x ((p.1, p.2.1), p.2.2) := rfl

@[simp] lemma assocLinInv_apply {ι κ τ : Type*}
    (x : ι × (κ × τ) → F) (p : (ι × κ) × τ) :
    assocLinInv (F := F) x p = x (p.1.1, (p.1.2, p.2)) := rfl

@[simp] lemma assocLin_comp_inv {ι κ τ : Type*} :
    (assocLin (F := F) (ι := ι) (κ := κ) (τ := τ)) ∘ₗ assocLinInv = LinearMap.id := by
  ext x p; rfl

@[simp] lemma assocLinInv_comp {ι κ τ : Type*} :
    (assocLinInv (F := F) (ι := ι) (κ := κ) (τ := τ)) ∘ₗ assocLin = LinearMap.id := by
  ext x p; rfl

lemma assocLin_single {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
    (a : ι) (b : κ) (c : τ) :
    assocLin (F := F) (Pi.single ((a, b), c) (1 : F)) = Pi.single (a, (b, c)) 1 := by
  funext ⟨a', b', c'⟩
  simp only [assocLin_apply, Pi.single_apply, Prod.mk.injEq, and_assoc]

lemma assocLinInv_single {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
    (a : ι) (b : κ) (c : τ) :
    assocLinInv (F := F) (Pi.single (a, (b, c)) (1 : F)) = Pi.single ((a, b), c) 1 := by
  funext ⟨⟨a', b'⟩, c'⟩
  simp only [assocLinInv_apply, Pi.single_apply, Prod.mk.injEq, and_assoc]

lemma assocLin_comp_kronMap {ι ι' κ κ' τ τ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (f : (ι → F) →ₗ[F] (ι' → F)) (g : (κ → F) →ₗ[F] (κ' → F))
    (h : (τ → F) →ₗ[F] (τ' → F)) :
    assocLin ∘ₗ kronMap (kronMap f g) h = kronMap f (kronMap g h) ∘ₗ assocLin := by
  apply linMap_ext_single
  intro ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [LinearMap.comp_apply, assocLin_single, assocLin_apply, kronMap_single]
  ring

/-- Diagonal linear endomorphism scaling coordinate `a` by `d a`. -/
def diagEnd {ι : Type*} (d : ι → F) : Module.End F (ι → F) where
  toFun x a := d a * x a
  map_add' x y := by funext a; simp [mul_add]
  map_smul' c x := by funext a; simp; ring

@[simp] lemma diagEnd_apply {ι : Type*} (d : ι → F) (x : ι → F) (a : ι) :
    diagEnd d x a = d a * x a := rfl

lemma diagEnd_single {ι : Type*} [DecidableEq ι] (d : ι → F) (a b : ι) :
    diagEnd d (Pi.single a 1) b = if b = a then d b else 0 := by
  simp [diagEnd_apply, Pi.single_apply]

lemma diagEnd_single_vec {ι : Type*} [DecidableEq ι] (d : ι → F) (a : ι) :
    diagEnd d (Pi.single a 1) = d a • Pi.single a 1 := by
  funext c
  by_cases h : c = a <;> simp [diagEnd_apply, h]

lemma diagEnd_comp {ι : Type*} (d₁ d₂ : ι → F) :
    diagEnd d₁ ∘ₗ diagEnd d₂ = diagEnd (fun a ↦ d₁ a * d₂ a) := by
  ext x a; simp [diagEnd_apply, mul_assoc]

@[simp] lemma diagEnd_one {ι : Type*} :
    diagEnd (fun _ : ι ↦ (1 : F)) = LinearMap.id := by
  ext x a; simp [diagEnd_apply]

lemma kronMap_diagEnd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d₁ : ι → F) (d₂ : κ → F) :
    kronMap (diagEnd d₁) (diagEnd d₂) = diagEnd (fun p : ι × κ ↦ d₁ p.1 * d₂ p.2) := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  simp only [kronMap_single, diagEnd_single, Prod.mk.injEq]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]

lemma swapLin_comp_diagEnd {ι κ : Type*} (d : ι × κ → F) :
    swapLin (F := F) ∘ₗ diagEnd d =
      diagEnd (fun p : κ × ι ↦ d (p.2, p.1)) ∘ₗ swapLin := by
  ext x p; rfl

end LinearCombinators

section WeightModules

variable {F : Type*} [Field F]

/-! ### 2. Height Function, Word Evaluation, and `G2WeightMod` -/

/-- Height of a $G_2$ weight: `g2Height μ = ⟨μ, ρ⟩_3 = 5 μ₁ + 9 μ₂`, taking values `1`
on $\alpha_0$ and `3` on $\alpha_1$. -/
def g2Height (μ : ℤ × ℤ) : ℤ := g2WeightForm3 μ (1, 1)

lemma g2Height_eq (μ : ℤ × ℤ) : g2Height μ = 5 * μ.1 + 9 * μ.2 := by
  simp only [g2Height, g2WeightForm3_eq]; ring

lemma g2Height_add (μ ν : ℤ × ℤ) : g2Height (μ + ν) = g2Height μ + g2Height ν := by
  simp only [g2Height_eq, Prod.fst_add, Prod.snd_add]; ring

lemma g2Height_sub (μ ν : ℤ × ℤ) : g2Height (μ - ν) = g2Height μ - g2Height ν := by
  simp only [g2Height_eq, Prod.fst_sub, Prod.snd_sub]; ring

lemma g2Height_rootVec (ν : ℕ × ℕ) :
    g2Height (g2RootVec ν) = (ν.1 : ℤ) + 3 * (ν.2 : ℤ) := by
  simp only [g2Height_eq, g2RootVec_def]; ring

@[simp] lemma g2Height_simpleRoot (i : Fin 2) :
    g2Height (g2SimpleRoot i) = (g2Deg i : ℤ) := by
  fin_cases i <;> simp [g2Height_eq]

/-- Evaluate a word `w : List (Fin 2)` in an operator family `T : Fin 2 → Module.End F V`. -/
def evalWordList {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) : List (Fin 2) → Module.End F V
  | [] => LinearMap.id
  | i :: w => T i ∘ₗ evalWordList T w

@[simp] lemma evalWordList_nil {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) : evalWordList T [] = LinearMap.id := rfl

@[simp] lemma evalWordList_cons {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) (i : Fin 2) (w : List (Fin 2)) :
    evalWordList T (i :: w) = T i ∘ₗ evalWordList T w := rfl

@[simp] lemma evalWordList_single {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) (i : Fin 2) : evalWordList T [i] = T i :=
  LinearMap.comp_id (T i)

lemma evalWordList_append {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) (w₁ w₂ : List (Fin 2)) :
    evalWordList T (w₁ ++ w₂) = evalWordList T w₁ ∘ₗ evalWordList T w₂ := by
  induction w₁ with
  | nil => simp [evalWordList]
  | cons i w₁ ih => simp [evalWordList, ih, LinearMap.comp_assoc]

/-- Evaluate an element of the free space `G2Free F ν` in an operator family `T`. -/
def evalFree {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) (ν : ℕ × ℕ) : G2Free F ν →ₗ[F] Module.End F V where
  toFun x := ∑ w : G2Word ν, x w • evalWordList T w.1
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

lemma evalFree_apply {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) (ν : ℕ × ℕ) (x : G2Free F ν) :
    evalFree T ν x = ∑ w : G2Word ν, x w • evalWordList T w.1 := rfl

@[simp] lemma evalFree_basisVec {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) {ν : ℕ × ℕ} (w : G2Word ν) :
    evalFree T ν (g2BasisVec w) = evalWordList T w.1 := by
  simp only [evalFree_apply, g2BasisVec_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ hu; simp [hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma evalFree_mulFree {V : Type*} [AddCommGroup V] [Module F V]
    (T : Fin 2 → Module.End F V) {ν₁ ν₂ : ℕ × ℕ}
    (x : G2Free F ν₁) (y : G2Free F ν₂) :
    evalFree T (ν₁ + ν₂) (mulFree ν₁ ν₂ x y) =
      evalFree T ν₁ x ∘ₗ evalFree T ν₂ y := by
  have hx : x = ∑ w₁ : G2Word ν₁, x w₁ • g2BasisVec w₁ := by
    funext w; simp [g2BasisVec_apply]
  have hy : y = ∑ w₂ : G2Word ν₂, y w₂ • g2BasisVec w₂ := by
    funext w; simp [g2BasisVec_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    mulFree_basisVec, evalFree_basisVec, G2Word.append_val, evalWordList_append,
    linMap_sum_comp, linMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
    Finset.smul_sum, smul_smul]

/-- Swap the two dual bases `b` and `bStar` using symmetry of `g2Pair`. -/
def G2DualBasis.swap {v : Fˣ} {ν : ℕ × ℕ} (D : G2DualBasis v ν) : G2DualBasis v ν where
  dim := D.dim
  b := D.bStar
  bStar := D.b
  repr_b x := by
    have h := D.repr_bStar x
    have heq : (∑ r : Fin D.dim, g2Pair v ν x (D.b r) • D.bStar r) =
        ∑ r : Fin D.dim, g2Pair v ν (D.b r) x • D.bStar r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [g2Pair_symm]
    rwa [heq]
  repr_bStar x := by
    have h := D.repr_b x
    have heq : (∑ r : Fin D.dim, g2Pair v ν (D.bStar r) x • D.b r) =
        ∑ r : Fin D.dim, g2Pair v ν x (D.bStar r) • D.b r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [g2Pair_symm]
    rwa [heq]

@[simp] lemma G2DualBasis.swap_dim {v : Fˣ} {ν : ℕ × ℕ} (D : G2DualBasis v ν) :
    D.swap.dim = D.dim := rfl

@[simp] lemma G2DualBasis.swap_b {v : Fˣ} {ν : ℕ × ℕ} (D : G2DualBasis v ν) (r : Fin D.dim) :
    D.swap.b r = D.bStar r := rfl

@[simp] lemma G2DualBasis.swap_bStar {v : Fˣ} {ν : ℕ × ℕ} (D : G2DualBasis v ν) (r : Fin D.dim) :
    D.swap.bStar r = D.b r := rfl

end WeightModules

/-- A finite-dimensional basis-indexed weight module for Lusztig's quantum group
$U_v(\mathfrak{g}_2)$ over `F` with parameter `v : Fˣ`. -/
structure G2WeightMod (F : Type*) [Field F] (v : Fˣ) where
  /-- Index type for the weight basis. -/
  ι : Type*
  /-- Finiteness of the basis index type. -/
  [fintype : Fintype ι]
  /-- Decidable equality on the basis index type. -/
  [decEq : DecidableEq ι]
  /-- Weight assignment for each basis element. -/
  wt : ι → ℤ × ℤ
  /-- Simple raising operators $E_0, E_1$. -/
  actE : Fin 2 → Module.End F (ι → F)
  /-- Simple lowering operators $F_0, F_1$. -/
  actF : Fin 2 → Module.End F (ι → F)
  actE_wt : ∀ i a b, actE i (Pi.single b 1) a ≠ 0 → wt a = wt b + g2SimpleRoot i
  actF_wt : ∀ i a b, actF i (Pi.single b 1) a ≠ 0 → wt a = wt b - g2SimpleRoot i
  actEF_comm : ∀ i j,
    actE i ∘ₗ actF j - actF j ∘ₗ actE i =
      if i = j then
        (g2Denom v i)⁻¹ •
          (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (wt a) (g2SimpleRoot i)) -
            diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (wt a) (g2SimpleRoot i))))
      else 0
  actE_rad : ∀ ν (x : G2Free F ν), x ∈ g2Rad v ν → evalFree actE ν x = 0
  actF_rad : ∀ ν (x : G2Free F ν), x ∈ g2Rad v ν → evalFree actF ν x = 0

attribute [instance] G2WeightMod.fintype G2WeightMod.decEq

section WeightModOps

variable {F : Type*} [Field F]

namespace G2WeightMod

variable {v : Fˣ} (M : G2WeightMod F v)

/-- Multidegree Cartan operator $K_\nu$ acting on weight $\mu$ by
$v^{\langle \mu, \nu \rangle_3}$. -/
def opKDeg (ν : ℕ × ℕ) : Module.End F (M.ι → F) :=
  diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (M.wt a) (g2RootVec ν))

lemma opKDeg_def (ν : ℕ × ℕ) :
    M.opKDeg ν = diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (M.wt a) (g2RootVec ν)) := rfl

/-- Inverse multidegree Cartan operator $K_\nu^{-1}$. -/
def opKDegInv (ν : ℕ × ℕ) : Module.End F (M.ι → F) :=
  diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (M.wt a) (g2RootVec ν)))

lemma opKDegInv_def (ν : ℕ × ℕ) :
    M.opKDegInv ν = diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (M.wt a) (g2RootVec ν))) := rfl

/-- Simple-root Cartan operator $K_i = K_{e_i}$. -/
def opK (i : Fin 2) : Module.End F (M.ι → F) := M.opKDeg (g2UnitDeg i)

lemma opK_def (i : Fin 2) : M.opK i = M.opKDeg (g2UnitDeg i) := rfl

/-- Inverse simple-root Cartan operator $K_i^{-1} = K_{e_i}^{-1}$. -/
def opKInv (i : Fin 2) : Module.End F (M.ι → F) := M.opKDegInv (g2UnitDeg i)

lemma opKInv_def (i : Fin 2) : M.opKInv i = M.opKDegInv (g2UnitDeg i) := rfl

/-- Evaluation of `G2Free F ν` on `M` via raising operators. -/
def evalE (ν : ℕ × ℕ) : G2Free F ν →ₗ[F] Module.End F (M.ι → F) := evalFree M.actE ν

lemma evalE_def (ν : ℕ × ℕ) : M.evalE ν = evalFree M.actE ν := rfl

lemma evalE_apply (ν : ℕ × ℕ) (x : G2Free F ν) :
    M.evalE ν x = ∑ w : G2Word ν, x w • evalWordList M.actE w.1 := rfl

/-- Evaluation of `G2Free F ν` on `M` via lowering operators. -/
def evalF (ν : ℕ × ℕ) : G2Free F ν →ₗ[F] Module.End F (M.ι → F) := evalFree M.actF ν

lemma evalF_def (ν : ℕ × ℕ) : M.evalF ν = evalFree M.actF ν := rfl

lemma evalF_apply (ν : ℕ × ℕ) (x : G2Free F ν) :
    M.evalF ν x = ∑ w : G2Word ν, x w • evalWordList M.actF w.1 := rfl

@[simp] lemma opKDeg_zero : M.opKDeg (0, 0) = LinearMap.id := by
  simp [opKDeg, g2WeightForm3_eq]

@[simp] lemma opKDegInv_zero : M.opKDegInv (0, 0) = LinearMap.id := by
  simp [opKDegInv, g2WeightForm3_eq]

lemma opKDeg_add (ν₁ ν₂ : ℕ × ℕ) :
    M.opKDeg (ν₁ + ν₂) = M.opKDeg ν₁ ∘ₗ M.opKDeg ν₂ := by
  simp only [opKDeg, diagEnd_comp]
  congr 1; funext a
  rw [g2RootVec_add]
  have hlin : g2WeightForm3 (M.wt a) (g2RootVec ν₁ + g2RootVec ν₂) =
      g2WeightForm3 (M.wt a) (g2RootVec ν₁) + g2WeightForm3 (M.wt a) (g2RootVec ν₂) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  rw [hlin, zpow_add₀ v.ne_zero]

lemma opKDegInv_add (ν₁ ν₂ : ℕ × ℕ) :
    M.opKDegInv (ν₁ + ν₂) = M.opKDegInv ν₁ ∘ₗ M.opKDegInv ν₂ := by
  simp only [opKDegInv, diagEnd_comp]
  congr 1; funext a
  rw [g2RootVec_add]
  have hlin : g2WeightForm3 (M.wt a) (g2RootVec ν₁ + g2RootVec ν₂) =
      g2WeightForm3 (M.wt a) (g2RootVec ν₁) + g2WeightForm3 (M.wt a) (g2RootVec ν₂) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  rw [hlin, neg_add, zpow_add₀ v.ne_zero]

lemma opKDeg_comp_inv (ν : ℕ × ℕ) : M.opKDeg ν ∘ₗ M.opKDegInv ν = LinearMap.id := by
  simp only [opKDeg, opKDegInv, diagEnd_comp]
  have h : (fun a : M.ι ↦ (v : F) ^ g2WeightForm3 (M.wt a) (g2RootVec ν) *
      (v : F) ^ (-g2WeightForm3 (M.wt a) (g2RootVec ν))) = fun _ ↦ 1 := by
    funext a; rw [← zpow_add₀ v.ne_zero, add_neg_cancel, zpow_zero]
  rw [h, diagEnd_one]

lemma opKDegInv_comp (ν : ℕ × ℕ) : M.opKDegInv ν ∘ₗ M.opKDeg ν = LinearMap.id := by
  simp only [opKDeg, opKDegInv, diagEnd_comp]
  have h : (fun a : M.ι ↦ (v : F) ^ (-g2WeightForm3 (M.wt a) (g2RootVec ν)) *
      (v : F) ^ g2WeightForm3 (M.wt a) (g2RootVec ν)) = fun _ ↦ 1 := by
    funext a; rw [← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero]
  rw [h, diagEnd_one]

lemma opK_eq_diag (i : Fin 2) :
    M.opK i = diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (M.wt a) (g2SimpleRoot i)) := by
  simp [opK, opKDeg]

lemma opKInv_eq_diag (i : Fin 2) :
    M.opKInv i = diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (M.wt a) (g2SimpleRoot i))) := by
  simp [opKInv, opKDegInv]

lemma opKDeg_comp_actE (ν : ℕ × ℕ) (i : Fin 2) :
    M.opKDeg ν ∘ₗ M.actE i =
      (v : F) ^ g2RootDot (g2UnitDeg i) ν • (M.actE i ∘ₗ M.opKDeg ν) := by
  apply linMap_ext_single
  intro b a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, opKDeg,
    diagEnd_apply, diagEnd_single_vec, map_smul]
  by_cases h0 : M.actE i (Pi.single b 1) a = 0
  · simp [h0]
  · have hwt := M.actE_wt i a b h0
    rw [hwt]
    have hlin : g2WeightForm3 (M.wt b + g2SimpleRoot i) (g2RootVec ν) =
        g2RootDot (g2UnitDeg i) ν + g2WeightForm3 (M.wt b) (g2RootVec ν) := by
      rw [← g2WeightForm3_rootVec, g2RootVec_unitDeg]
      simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
    rw [hlin, zpow_add₀ v.ne_zero]; ring

lemma actE_comp_opKDeg (ν : ℕ × ℕ) (i : Fin 2) :
    M.actE i ∘ₗ M.opKDeg ν =
      (v : F) ^ (-g2RootDot (g2UnitDeg i) ν) • (M.opKDeg ν ∘ₗ M.actE i) := by
  rw [M.opKDeg_comp_actE ν i, smul_smul, ← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero,
    one_smul]

lemma opKDegInv_comp_actE (ν : ℕ × ℕ) (i : Fin 2) :
    M.opKDegInv ν ∘ₗ M.actE i =
      (v : F) ^ (-g2RootDot (g2UnitDeg i) ν) • (M.actE i ∘ₗ M.opKDegInv ν) := by
  apply linMap_ext_single
  intro b a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, opKDegInv,
    diagEnd_apply, diagEnd_single_vec, map_smul]
  by_cases h0 : M.actE i (Pi.single b 1) a = 0
  · simp [h0]
  · have hwt := M.actE_wt i a b h0
    rw [hwt]
    have hlin : -g2WeightForm3 (M.wt b + g2SimpleRoot i) (g2RootVec ν) =
        -g2RootDot (g2UnitDeg i) ν + (-g2WeightForm3 (M.wt b) (g2RootVec ν)) := by
      rw [← g2WeightForm3_rootVec, g2RootVec_unitDeg]
      simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
    rw [hlin, zpow_add₀ v.ne_zero]; ring

lemma opKDeg_comp_actF (ν : ℕ × ℕ) (i : Fin 2) :
    M.opKDeg ν ∘ₗ M.actF i =
      (v : F) ^ (-g2RootDot (g2UnitDeg i) ν) • (M.actF i ∘ₗ M.opKDeg ν) := by
  apply linMap_ext_single
  intro b a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, opKDeg,
    diagEnd_apply, diagEnd_single_vec, map_smul]
  by_cases h0 : M.actF i (Pi.single b 1) a = 0
  · simp [h0]
  · have hwt := M.actF_wt i a b h0
    rw [hwt]
    have hlin : g2WeightForm3 (M.wt b - g2SimpleRoot i) (g2RootVec ν) =
        -g2RootDot (g2UnitDeg i) ν + g2WeightForm3 (M.wt b) (g2RootVec ν) := by
      rw [← g2WeightForm3_rootVec, g2RootVec_unitDeg]
      simp only [g2WeightForm3_eq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hlin, zpow_add₀ v.ne_zero]; ring

lemma opKDegInv_comp_actF (ν : ℕ × ℕ) (i : Fin 2) :
    M.opKDegInv ν ∘ₗ M.actF i =
      (v : F) ^ g2RootDot (g2UnitDeg i) ν • (M.actF i ∘ₗ M.opKDegInv ν) := by
  apply linMap_ext_single
  intro b a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, opKDegInv,
    diagEnd_apply, diagEnd_single_vec, map_smul]
  by_cases h0 : M.actF i (Pi.single b 1) a = 0
  · simp [h0]
  · have hwt := M.actF_wt i a b h0
    rw [hwt]
    have hlin : -g2WeightForm3 (M.wt b - g2SimpleRoot i) (g2RootVec ν) =
        g2RootDot (g2UnitDeg i) ν + (-g2WeightForm3 (M.wt b) (g2RootVec ν)) := by
      rw [← g2WeightForm3_rootVec, g2RootVec_unitDeg]
      simp only [g2WeightForm3_eq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hlin, zpow_add₀ v.ne_zero]; ring

lemma actF_comp_opKDegInv (ν : ℕ × ℕ) (i : Fin 2) :
    M.actF i ∘ₗ M.opKDegInv ν =
      (v : F) ^ (-g2RootDot (g2UnitDeg i) ν) • (M.opKDegInv ν ∘ₗ M.actF i) := by
  rw [M.opKDegInv_comp_actF ν i, smul_smul, ← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero,
    one_smul]

lemma opKDeg_comp_evalWordF (ν : ℕ × ℕ) (w : List (Fin 2)) :
    M.opKDeg ν ∘ₗ evalWordList M.actF w =
      (v : F) ^ (-g2RootDot (wordDeg w) ν) • (evalWordList M.actF w ∘ₗ M.opKDeg ν) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [evalWordList_cons, ← LinearMap.comp_assoc, M.opKDeg_comp_actF,
      LinearMap.smul_comp, LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul,
      ← zpow_add₀ v.ne_zero, wordDeg_cons, g2RootDot_add_left, neg_add, LinearMap.comp_assoc]

lemma opKDegInv_comp_evalWordE (ν : ℕ × ℕ) (w : List (Fin 2)) :
    M.opKDegInv ν ∘ₗ evalWordList M.actE w =
      (v : F) ^ (-g2RootDot (wordDeg w) ν) • (evalWordList M.actE w ∘ₗ M.opKDegInv ν) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [evalWordList_cons, ← LinearMap.comp_assoc, M.opKDegInv_comp_actE,
      LinearMap.smul_comp, LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul,
      ← zpow_add₀ v.ne_zero, wordDeg_cons, g2RootDot_add_left, neg_add, LinearMap.comp_assoc]

lemma evalWordE_wt (w : List (Fin 2)) (a b : M.ι)
    (h : evalWordList M.actE w (Pi.single b 1) a ≠ 0) :
    M.wt a = M.wt b + g2RootVec (wordDeg w) := by
  induction w generalizing a with
  | nil =>
    simp only [evalWordList_nil, LinearMap.id_apply, Pi.single_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not] at h
    subst h; simp
  | cons i w ih =>
    rw [evalWordList_cons, LinearMap.comp_apply] at h
    have hex : evalWordList M.actE w (Pi.single b 1) =
        ∑ c : M.ι, evalWordList M.actE w (Pi.single b 1) c • Pi.single c 1 := by
      funext c; simp [Pi.single_apply]
    rw [hex, map_sum, Finset.sum_apply] at h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hc
    have h1 := M.actE_wt i a c hc.2
    have h2 := ih c hc.1
    rw [h1, h2, wordDeg_cons, g2RootVec_add, g2RootVec_unitDeg]
    abel

lemma evalWordF_wt (w : List (Fin 2)) (a b : M.ι)
    (h : evalWordList M.actF w (Pi.single b 1) a ≠ 0) :
    M.wt a = M.wt b - g2RootVec (wordDeg w) := by
  induction w generalizing a with
  | nil =>
    simp only [evalWordList_nil, LinearMap.id_apply, Pi.single_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not] at h
    subst h
    ext <;> simp
  | cons i w ih =>
    rw [evalWordList_cons, LinearMap.comp_apply] at h
    have hex : evalWordList M.actF w (Pi.single b 1) =
        ∑ c : M.ι, evalWordList M.actF w (Pi.single b 1) c • Pi.single c 1 := by
      funext c; simp [Pi.single_apply]
    rw [hex, map_sum, Finset.sum_apply] at h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hc
    have h1 := M.actF_wt i a c hc.2
    have h2 := ih c hc.1
    rw [h1, h2, wordDeg_cons, g2RootVec_add, g2RootVec_unitDeg]
    abel

lemma evalE_wt {ν : ℕ × ℕ} (x : G2Free F ν) (a b : M.ι)
    (h : M.evalE ν x (Pi.single b 1) a ≠ 0) :
    M.wt a = M.wt b + g2RootVec ν := by
  simp only [evalE, evalFree, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← w.2]
  exact M.evalWordE_wt w.1 a b (right_ne_zero_of_mul hw)

lemma evalF_wt {ν : ℕ × ℕ} (x : G2Free F ν) (a b : M.ι)
    (h : M.evalF ν x (Pi.single b 1) a ≠ 0) :
    M.wt a = M.wt b - g2RootVec ν := by
  simp only [evalF, evalFree, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← w.2]
  exact M.evalWordF_wt w.1 a b (right_ne_zero_of_mul hw)

/-- Maximum height difference across basis elements of `M`. -/
def heightSpan : ℕ :=
  Finset.univ.sup (fun p : M.ι × M.ι ↦ (g2Height (M.wt p.1) - g2Height (M.wt p.2)).toNat)

lemma height_sub_le_heightSpan (a b : M.ι) :
    g2Height (M.wt a) - g2Height (M.wt b) ≤ (M.heightSpan : ℤ) := by
  have hle : (g2Height (M.wt a) - g2Height (M.wt b)).toNat ≤ M.heightSpan :=
    Finset.le_sup (f := fun p : M.ι × M.ι ↦ (g2Height (M.wt p.1) - g2Height (M.wt p.2)).toNat)
      (Finset.mem_univ (a, b))
  have h1 : g2Height (M.wt a) - g2Height (M.wt b) ≤
      ((g2Height (M.wt a) - g2Height (M.wt b)).toNat : ℤ) := Int.self_le_toNat _
  exact h1.trans (Int.ofNat_le.mpr hle)

lemma evalE_eq_zero_of_height_gt {ν : ℕ × ℕ} (hν : M.heightSpan < ν.1 + 3 * ν.2)
    (x : G2Free F ν) : M.evalE ν x = 0 := by
  apply linMap_ext_single
  intro b a
  by_contra hne
  have hwt := M.evalE_wt x a b hne
  have hh := congrArg g2Height hwt
  rw [g2Height_add, g2Height_rootVec] at hh
  have hle := M.height_sub_le_heightSpan a b
  omega

lemma evalF_eq_zero_of_height_gt {ν : ℕ × ℕ} (hν : M.heightSpan < ν.1 + 3 * ν.2)
    (x : G2Free F ν) : M.evalF ν x = 0 := by
  apply linMap_ext_single
  intro b a
  by_contra hne
  have hwt := M.evalF_wt x a b hne
  have hh := congrArg g2Height hwt
  rw [g2Height_sub, g2Height_rootVec] at hh
  have hle := M.height_sub_le_heightSpan b a
  omega

end G2WeightMod

end WeightModOps

/-- Trivial 1-dimensional $U_v(\mathfrak{g}_2)$-module of weight $(0, 0)$. -/
def G2WeightMod.trivial (F : Type*) [Field F] (v : Fˣ) : G2WeightMod F v where
  ι := Unit
  wt _ := (0, 0)
  actE _ := 0
  actF _ := 0
  actE_wt _ _ _ h := (h rfl).elim
  actF_wt _ _ _ h := (h rfl).elim
  actEF_comm i j := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, LinearMap.comp_zero, sub_self, g2WeightForm3_eq]
      simp
    · simp [hij]
  actE_rad ν x hx := by
    by_cases hν : ν = (0, 0)
    · subst hν
      have hx0 : x G2Word.nil = 0 := by
        have h := (mem_g2Rad_iff_basis v).mp hx G2Word.nil
        rw [g2Pair_basisVec_right, Fintype.sum_unique] at h
        have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
        rw [hdef] at h
        simpa using h
      simp only [evalFree_apply]
      rw [Fintype.sum_unique]
      have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
      rw [hdef, hx0, zero_smul]
    · simp only [evalFree_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      cases hw : w.1 with
      | nil =>
        have : ν = (0, 0) := by rw [← w.2, hw]; rfl
        exact (hν this).elim
      | cons i u => simp [evalWordList]
  actF_rad ν x hx := by
    by_cases hν : ν = (0, 0)
    · subst hν
      have hx0 : x G2Word.nil = 0 := by
        have h := (mem_g2Rad_iff_basis v).mp hx G2Word.nil
        rw [g2Pair_basisVec_right, Fintype.sum_unique] at h
        have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
        rw [hdef] at h
        simpa using h
      simp only [evalFree_apply]
      rw [Fintype.sum_unique]
      have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
      rw [hdef, hx0, zero_smul]
    · simp only [evalFree_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      cases hw : w.1 with
      | nil =>
        have : ν = (0, 0) := by rw [← w.2, hw]; rfl
        exact (hν this).elim
      | cons i u => simp [evalWordList]

section WeightModHoms

variable {F : Type*} [Field F]

/-- A $U_v(\mathfrak{g}_2)$-module homomorphism between weight modules. -/
structure G2ModHom {v : Fˣ} (M N : G2WeightMod F v) where
  /-- Underlying `F`-linear map between weight-basis spaces. -/
  toFun : (M.ι → F) →ₗ[F] (N.ι → F)
  map_wt : ∀ a b, toFun (Pi.single a 1) b ≠ 0 → N.wt b = M.wt a
  map_E : ∀ i : Fin 2, toFun ∘ₗ M.actE i = N.actE i ∘ₗ toFun
  map_F : ∀ i : Fin 2, toFun ∘ₗ M.actF i = N.actF i ∘ₗ toFun

namespace G2ModHom

variable {v : Fˣ}

/-- Identity module homomorphism. -/
def id (M : G2WeightMod F v) : G2ModHom M M where
  toFun := LinearMap.id
  map_wt a b h := by
    simp only [LinearMap.id_apply, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, Decidable.not_not] at h
    rw [h]
  map_E _ := rfl
  map_F _ := rfl

/-- Composition of module homomorphisms. -/
def comp {M N P : G2WeightMod F v} (g : G2ModHom N P) (f : G2ModHom M N) : G2ModHom M P where
  toFun := g.toFun ∘ₗ f.toFun
  map_wt a c h := by
    rw [LinearMap.comp_apply] at h
    have hf : f.toFun (Pi.single a 1) =
        ∑ b : N.ι, f.toFun (Pi.single a 1) b • Pi.single b 1 := by
      funext b; simp [Pi.single_apply]
    rw [hf, map_sum, Finset.sum_apply] at h
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hb
    exact (g.map_wt b c hb.2).trans (f.map_wt a b hb.1)
  map_E i := by rw [LinearMap.comp_assoc, f.map_E i, ← LinearMap.comp_assoc, g.map_E i,
    LinearMap.comp_assoc]
  map_F i := by rw [LinearMap.comp_assoc, f.map_F i, ← LinearMap.comp_assoc, g.map_F i,
    LinearMap.comp_assoc]

lemma map_opKDeg {M N : G2WeightMod F v} (f : G2ModHom M N) (ν : ℕ × ℕ) :
    f.toFun ∘ₗ M.opKDeg ν = N.opKDeg ν ∘ₗ f.toFun := by
  apply linMap_ext_single
  intro a b
  simp only [LinearMap.comp_apply, G2WeightMod.opKDeg, diagEnd_apply, diagEnd_single_vec, map_smul,
    Pi.smul_apply, smul_eq_mul]
  by_cases h0 : f.toFun (Pi.single a 1) b = 0
  · simp [h0]
  · rw [f.map_wt a b h0]

lemma map_opKDegInv {M N : G2WeightMod F v} (f : G2ModHom M N) (ν : ℕ × ℕ) :
    f.toFun ∘ₗ M.opKDegInv ν = N.opKDegInv ν ∘ₗ f.toFun := by
  apply linMap_ext_single
  intro a b
  simp only [LinearMap.comp_apply, G2WeightMod.opKDegInv, diagEnd_apply, diagEnd_single_vec,
    map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : f.toFun (Pi.single a 1) b = 0
  · simp [h0]
  · rw [f.map_wt a b h0]

lemma map_evalWordE {M N : G2WeightMod F v} (f : G2ModHom M N) (w : List (Fin 2)) :
    f.toFun ∘ₗ evalWordList M.actE w = evalWordList N.actE w ∘ₗ f.toFun := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [evalWordList_cons, evalWordList_cons, ← LinearMap.comp_assoc, f.map_E i,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma map_evalWordF {M N : G2WeightMod F v} (f : G2ModHom M N) (w : List (Fin 2)) :
    f.toFun ∘ₗ evalWordList M.actF w = evalWordList N.actF w ∘ₗ f.toFun := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [evalWordList_cons, evalWordList_cons, ← LinearMap.comp_assoc, f.map_F i,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma map_evalE {M N : G2WeightMod F v} (f : G2ModHom M N) {ν : ℕ × ℕ} (x : G2Free F ν) :
    f.toFun ∘ₗ M.evalE ν x = N.evalE ν x ∘ₗ f.toFun := by
  simp only [G2WeightMod.evalE, evalFree, LinearMap.coe_mk, AddHom.coe_mk,
    linMap_comp_sum, linMap_sum_comp, LinearMap.comp_smul, LinearMap.smul_comp]
  refine Finset.sum_congr rfl fun w _ ↦ by rw [f.map_evalWordE w.1]

lemma map_evalF {M N : G2WeightMod F v} (f : G2ModHom M N) {ν : ℕ × ℕ} (x : G2Free F ν) :
    f.toFun ∘ₗ M.evalF ν x = N.evalF ν x ∘ₗ f.toFun := by
  simp only [G2WeightMod.evalF, evalFree, LinearMap.coe_mk, AddHom.coe_mk,
    linMap_comp_sum, linMap_sum_comp, LinearMap.comp_smul, LinearMap.smul_comp]
  refine Finset.sum_congr rfl fun w _ ↦ by rw [f.map_evalWordF w.1]

end G2ModHom

end WeightModHoms

end G2Quantum

end CategoryTheory
