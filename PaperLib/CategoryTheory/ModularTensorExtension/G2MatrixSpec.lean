module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumTensor

import Mathlib.Tactic.Ring

/-!
# Matrix Specialization and Homomorphism Algebra for $U_v(\mathfrak{g}_2)$

This module provides general subring-entry closure, base-change specialization along any ring
homomorphism `φ : R →+* F'`, the Laurent subring $\mathbb{Z}[v, v^{-1}]$, and algebraic
combinators on `G2ModHom` morphisms of finite-dimensional weight modules.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section MatrixSubring

variable {F F' : Type*} [Field F] [Field F']

/-- A linear map `f : (α → F) →ₗ[F] (β → F)` has all matrix entries in the subring `R`. -/
def HasMatEntries {α β : Type*} [DecidableEq α] (R : Subring F)
    (f : (α → F) →ₗ[F] (β → F)) : Prop :=
  ∀ (a : α) (b : β), f (Pi.single a 1) b ∈ R

/-- A vector `x : α → F` has all coordinates in the subring `R`. -/
def HasVecEntries {α : Type*} (R : Subring F) (x : α → F) : Prop :=
  ∀ a : α, x a ∈ R

/-- Base-change specialization of a linear map with entries in `R` along `φ : R →+* F'`. -/
def mapMat {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    (f : (α → F) →ₗ[F] (β → F)) (hf : HasMatEntries R f) :
    (α → F') →ₗ[F'] (β → F') where
  toFun x b := ∑ a : α, φ ⟨f (Pi.single a 1) b, hf a b⟩ * x a
  map_add' x y := by funext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Base-change specialization of a vector with coordinates in `R` along `φ : R →+* F'`. -/
def mapVec {α : Type*} {R : Subring F} (φ : R →+* F') (x : α → F) (hx : HasVecEntries R x) :
    α → F' :=
  fun a ↦ φ ⟨x a, hx a⟩

@[simp] lemma mapVec_apply {α : Type*} {R : Subring F} (φ : R →+* F')
    (x : α → F) (hx : HasVecEntries R x) (a : α) :
    mapVec φ x hx a = φ ⟨x a, hx a⟩ := rfl

@[simp] lemma mapMat_single {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') (f : (α → F) →ₗ[F] (β → F)) (hf : HasMatEntries R f)
    (a : α) (b : β) :
    mapMat φ f hf (Pi.single a 1) b = φ ⟨f (Pi.single a 1) b, hf a b⟩ := by
  change ∑ a' : α, φ ⟨f (Pi.single a' 1) b, hf a' b⟩ *
      (Pi.single a (1 : F') : α → F') a' = _
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [Pi.single_eq_of_ne ha']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma mapMat_proof_irrel {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') (f : (α → F) →ₗ[F] (β → F)) (hf₁ hf₂ : HasMatEntries R f) :
    mapMat φ f hf₁ = mapMat φ f hf₂ :=
  linMap_ext_single fun a b ↦ by simp

lemma mapMat_eq_of_entries {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') (f : (α → F) →ₗ[F] (β → F)) (hf : HasMatEntries R f)
    (g : (α → F') →ₗ[F'] (β → F'))
    (h : ∀ a b, g (Pi.single a 1) b = φ ⟨f (Pi.single a 1) b, hf a b⟩) :
    mapMat φ f hf = g :=
  linMap_ext_single fun a b ↦ by rw [mapMat_single, h]

lemma HasMatEntries.of_le {α β : Type*} [DecidableEq α] {R S : Subring F}
    {f : (α → F) →ₗ[F] (β → F)} (hRS : R ≤ S) (hf : HasMatEntries R f) :
    HasMatEntries S f :=
  fun a b ↦ hRS (hf a b)

lemma HasVecEntries.of_le {α : Type*} {R S : Subring F}
    {x : α → F} (hRS : R ≤ S) (hx : HasVecEntries R x) :
    HasVecEntries S x :=
  fun a ↦ hRS (hx a)

lemma hasMatEntries_id {α : Type*} [DecidableEq α] (R : Subring F) :
    HasMatEntries R (LinearMap.id (R := F) (M := α → F)) := fun a b ↦ by
  simp only [LinearMap.id_apply, Pi.single_apply]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma hasMatEntries_zero {α β : Type*} [DecidableEq α] (R : Subring F) :
    HasMatEntries R (0 : (α → F) →ₗ[F] (β → F)) := fun _ _ ↦ by
  simp [R.zero_mem]

lemma HasMatEntries.add {α β : Type*} [DecidableEq α] {R : Subring F}
    {f g : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    HasMatEntries R (f + g) := fun a b ↦ R.add_mem (hf a b) (hg a b)

lemma HasMatEntries.sub {α β : Type*} [DecidableEq α] {R : Subring F}
    {f g : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    HasMatEntries R (f - g) := fun a b ↦ R.sub_mem (hf a b) (hg a b)

lemma HasMatEntries.neg {α β : Type*} [DecidableEq α] {R : Subring F}
    {f : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) :
    HasMatEntries R (-f) := fun a b ↦ R.neg_mem (hf a b)

lemma HasMatEntries.smul {α β : Type*} [DecidableEq α] {R : Subring F}
    {c : F} {f : (α → F) →ₗ[F] (β → F)} (hc : c ∈ R) (hf : HasMatEntries R f) :
    HasMatEntries R (c • f) := fun a b ↦ R.mul_mem hc (hf a b)

lemma HasMatEntries.comp {α β γ : Type*} [Finite β] [DecidableEq α] [DecidableEq β]
    {R : Subring F} {g : (β → F) →ₗ[F] (γ → F)} {f : (α → F) →ₗ[F] (β → F)}
    (hg : HasMatEntries R g) (hf : HasMatEntries R f) :
    HasMatEntries R (g ∘ₗ f) := fun a c ↦ by
  cases nonempty_fintype β
  have hexp : f (Pi.single a 1) = ∑ b : β, f (Pi.single a 1) b • Pi.single b 1 := by
    funext b; simp [Pi.single_apply]
  rw [LinearMap.comp_apply, hexp, map_sum, Finset.sum_apply]
  refine R.sum_mem fun b _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact R.mul_mem (hf a b) (hg b c)

lemma HasMatEntries.pow {α : Type*} [Finite α] [DecidableEq α] {R : Subring F}
    {f : Module.End F (α → F)} (hf : HasMatEntries R f) : ∀ n : ℕ, HasMatEntries R (f ^ n)
  | 0 => hasMatEntries_id R
  | n + 1 => by rw [pow_succ']; exact hf.comp (hf.pow n)

lemma HasMatEntries.kronMap {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] {R : Subring F}
    {f : (α₁ → F) →ₗ[F] (β₁ → F)} {g : (α₂ → F) →ₗ[F] (β₂ → F)}
    (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    HasMatEntries R (kronMap f g) := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
  rw [kronMap_single]; exact R.mul_mem (hf a₁ b₁) (hg a₂ b₂)

lemma hasMatEntries_swapLin {α β : Type*} [DecidableEq α] [DecidableEq β] (R : Subring F) :
    HasMatEntries R (swapLin (F := F) (ι := α) (κ := β)) := fun ⟨a, b⟩ ⟨b', a'⟩ ↦ by
  simp only [swapLin_apply, Pi.single_apply]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma hasMatEntries_diagEnd {α : Type*} [DecidableEq α] {R : Subring F} {d : α → F}
    (hd : ∀ a, d a ∈ R) : HasMatEntries R (diagEnd d) := fun a b ↦ by
  simp only [diagEnd_apply, Pi.single_apply]
  split_ifs
  · simpa using hd b
  · simp [R.zero_mem]

lemma HasMatEntries.apply_vec {α β : Type*} [Finite α] [DecidableEq α] {R : Subring F}
    {f : (α → F) →ₗ[F] (β → F)} {x : α → F}
    (hf : HasMatEntries R f) (hx : HasVecEntries R x) : HasVecEntries R (f x) := fun b ↦ by
  cases nonempty_fintype α
  have hexp : x = ∑ a : α, x a • Pi.single a 1 := by funext a; simp [Pi.single_apply]
  rw [hexp, map_sum, Finset.sum_apply]
  refine R.sum_mem fun a _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact R.mul_mem (hx a) (hf a b)

@[simp] lemma mapMat_id {α : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') :
    mapMat φ (LinearMap.id (R := F) (M := α → F)) (hasMatEntries_id R) = LinearMap.id :=
  linMap_ext_single fun a b ↦ by
    rw [mapMat_single]
    conv_rhs => rw [LinearMap.id_apply]
    by_cases h : b = a
    · have h1 : (⟨LinearMap.id (R := F) (M := α → F) (Pi.single a 1) b,
          hasMatEntries_id R a b⟩ : R) = 1 :=
        Subtype.ext (by simp [h])
      rw [h1, map_one, h, Pi.single_eq_same]
    · have h0 : (⟨LinearMap.id (R := F) (M := α → F) (Pi.single a 1) b,
          hasMatEntries_id R a b⟩ : R) = 0 :=
        Subtype.ext (by simp [h])
      rw [h0, map_zero, Pi.single_eq_of_ne h]

@[simp] lemma mapMat_zero {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') :
    mapMat φ (0 : (α → F) →ₗ[F] (β → F)) (hasMatEntries_zero R) = 0 :=
  linMap_ext_single fun a b ↦ by
    rw [mapMat_single]
    have h0 : (⟨(0 : (α → F) →ₗ[F] (β → F)) (Pi.single a 1) b,
        hasMatEntries_zero R a b⟩ : R) = 0 := Subtype.ext rfl
    rw [h0, map_zero]; rfl

lemma mapMat_add {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    {f g : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    mapMat φ (f + g) (hf.add hg) = mapMat φ f hf + mapMat φ g hg :=
  linMap_ext_single fun a b ↦ by
    rw [mapMat_single]
    conv_rhs => rw [LinearMap.add_apply, Pi.add_apply, mapMat_single, mapMat_single, ← map_add]
    rfl

lemma mapMat_sub {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    {f g : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    mapMat φ (f - g) (hf.sub hg) = mapMat φ f hf - mapMat φ g hg :=
  linMap_ext_single fun a b ↦ by
    rw [mapMat_single]
    conv_rhs => rw [LinearMap.sub_apply, Pi.sub_apply, mapMat_single, mapMat_single, ← map_sub]
    rfl

lemma mapMat_smul {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    {c : F} (hc : c ∈ R) {f : (α → F) →ₗ[F] (β → F)} (hf : HasMatEntries R f) :
    mapMat φ (c • f) (hf.smul hc) = φ ⟨c, hc⟩ • mapMat φ f hf :=
  linMap_ext_single fun a b ↦ by
    rw [mapMat_single]
    conv_rhs => rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mapMat_single, ← map_mul]
    rfl

lemma mapMat_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {R : Subring F} (φ : R →+* F')
    {g : (β → F) →ₗ[F] (γ → F)} {f : (α → F) →ₗ[F] (β → F)}
    (hg : HasMatEntries R g) (hf : HasMatEntries R f) :
    mapMat φ (g ∘ₗ f) (hg.comp hf) = mapMat φ g hg ∘ₗ mapMat φ f hf := by
  refine linMap_ext_single fun a c ↦ ?_
  rw [mapMat_single]
  conv_rhs => rw [LinearMap.comp_apply]
  have hf_exp : f (Pi.single a 1) = ∑ b : β, f (Pi.single a 1) b • Pi.single b 1 := by
    funext b; simp [Pi.single_apply]
  have hmf_exp : mapMat φ f hf (Pi.single a 1) =
      ∑ b : β, φ ⟨f (Pi.single a 1) b, hf a b⟩ • Pi.single b 1 := by
    funext b; simp [Pi.single_apply]
  rw [hmf_exp, map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, mapMat_single, ← map_mul]
  rw [← map_sum]
  congr 1; apply Subtype.ext
  change (g (f (Pi.single a 1))) c =
    R.subtype (∑ b : β,
      (⟨f (Pi.single a 1) b, hf a b⟩ : R) * ⟨g (Pi.single b 1) c, hg b c⟩)
  rw [map_sum]
  simp_rw [map_mul, Subring.coe_subtype]
  conv_lhs => rw [hf_exp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ by simp

lemma mapMat_pow {α : Type*} [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    {f : Module.End F (α → F)} (hf : HasMatEntries R f) :
    ∀ n : ℕ, mapMat φ (f ^ n) (hf.pow n) = mapMat φ f hf ^ n
  | 0 => mapMat_id φ
  | n + 1 => by
    have hpow : f ^ (n + 1) = f ∘ₗ (f ^ n) := pow_succ' f n
    have hfn : HasMatEntries R (f ^ n) := hf.pow n
    have heq : mapMat φ (f ^ (n + 1)) (hf.pow (n + 1)) =
        mapMat φ (f ∘ₗ (f ^ n)) (hf.comp hfn) :=
      linMap_ext_single fun a b ↦ by
        rw [mapMat_single, mapMat_single]
        congr 1; apply Subtype.ext
        change (f ^ (n + 1)) (Pi.single a 1) b = (f ∘ₗ (f ^ n)) (Pi.single a 1) b
        rw [hpow]
    rw [heq, mapMat_comp φ hf hfn, mapMat_pow φ hf n, pow_succ']; rfl

lemma mapMat_kronMap {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] {R : Subring F} (φ : R →+* F')
    {f : (α₁ → F) →ₗ[F] (β₁ → F)} {g : (α₂ → F) →ₗ[F] (β₂ → F)}
    (hf : HasMatEntries R f) (hg : HasMatEntries R g) :
    mapMat φ (kronMap f g) (hf.kronMap hg) = kronMap (mapMat φ f hf) (mapMat φ g hg) :=
  linMap_ext_single fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
    rw [mapMat_single]
    conv_rhs => rw [kronMap_single, mapMat_single, mapMat_single, ← map_mul]
    congr 1; exact Subtype.ext (kronMap_single f g a₁ a₂ (b₁, b₂))

lemma mapMat_swapLin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {R : Subring F} (φ : R →+* F') :
    mapMat φ (swapLin (F := F) (ι := α) (κ := β)) (hasMatEntries_swapLin R) = swapLin :=
  linMap_ext_single fun ⟨a, b⟩ ⟨b', a'⟩ ↦ by
    rw [mapMat_single]
    conv_rhs => rw [swapLin_apply]
    by_cases h : (a', b') = (a, b)
    · have h1 : (⟨swapLin (Pi.single (a, b) (1 : F)) (b', a'),
          hasMatEntries_swapLin R (a, b) (b', a')⟩ : R) = 1 := Subtype.ext (by
        simp [swapLin_apply, h])
      rw [h1, map_one, h, Pi.single_eq_same]
    · have h0 : (⟨swapLin (Pi.single (a, b) (1 : F)) (b', a'),
          hasMatEntries_swapLin R (a, b) (b', a')⟩ : R) = 0 := Subtype.ext (by
        simp [swapLin_apply, h])
      rw [h0, map_zero, Pi.single_eq_of_ne h]

lemma mapMat_apply_mapVec {α β : Type*} [Fintype α] [DecidableEq α] {R : Subring F}
    (φ : R →+* F') {f : (α → F) →ₗ[F] (β → F)} {x : α → F}
    (hf : HasMatEntries R f) (hx : HasVecEntries R x) :
    mapMat φ f hf (mapVec φ x hx) = mapVec φ (f x) (hf.apply_vec hx) := by
  funext b
  change ∑ a : α, φ ⟨f (Pi.single a 1) b, hf a b⟩ * φ ⟨x a, hx a⟩ = φ ⟨f x b, _⟩
  simp_rw [← map_mul]; rw [← map_sum]
  congr 1; apply Subtype.ext
  change R.subtype (∑ a : α, (⟨f (Pi.single a 1) b, hf a b⟩ : R) * ⟨x a, hx a⟩) = f x b
  rw [map_sum]
  simp_rw [map_mul, Subring.coe_subtype]
  have hexp : x = ∑ a : α, x a • Pi.single a 1 := by funext a; simp [Pi.single_apply]
  conv_rhs => rw [hexp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The Laurent subring $\mathbb{Z}[v, v^{-1}] \subset F$ generated by `v` and `v⁻¹`. -/
def laurentSubring (v : Fˣ) : Subring F :=
  Subring.closure {(v : F), (v : F)⁻¹}

lemma mem_laurentSubring_v (v : Fˣ) : (v : F) ∈ laurentSubring v :=
  Subring.subset_closure (Set.mem_insert _ _)

lemma mem_laurentSubring_v_inv (v : Fˣ) : (v : F)⁻¹ ∈ laurentSubring v :=
  Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma mem_laurentSubring_zpow (v : Fˣ) (n : ℤ) : (v : F) ^ n ∈ laurentSubring v := by
  cases n with
  | ofNat m =>
    change (v : F) ^ (m : ℤ) ∈ laurentSubring v
    rw [zpow_natCast]; exact (laurentSubring v).pow_mem (mem_laurentSubring_v v) m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact (laurentSubring v).pow_mem (mem_laurentSubring_v_inv v) (m + 1)

lemma laurentSubring_le_of_mem {R : Subring F} {v : Fˣ}
    (hv : (v : F) ∈ R) (hvInv : (v : F)⁻¹ ∈ R) : laurentSubring v ≤ R := by
  rw [laurentSubring, Subring.closure_le]
  intro x hx; rcases hx with rfl | rfl
  · exact hv
  · exact hvInv

lemma map_zpow_of_map_v {R : Subring F} (φ : R →+* F') {v : Fˣ} {v' : F'ˣ}
    (hv : (v : F) ∈ R) (hvInv : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℤ) :
    φ ⟨(v : F) ^ n, laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v n)⟩ =
      (v' : F') ^ n := by
  have hinv : φ ⟨(v : F)⁻¹, hvInv⟩ = (v' : F')⁻¹ := by
    have hmul : φ ⟨(v : F), hv⟩ * φ ⟨(v : F)⁻¹, hvInv⟩ = 1 := by
      have h1 : (⟨(v : F), hv⟩ : R) * ⟨(v : F)⁻¹, hvInv⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ v.ne_zero)
      rw [← map_mul, h1, map_one]
    rw [hφ] at hmul; exact eq_inv_of_mul_eq_one_right hmul
  cases n with
  | ofNat m =>
    have hm : (v : F) ^ Int.ofNat m ∈ R :=
      laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v (Int.ofNat m))
    have heq : (⟨(v : F) ^ Int.ofNat m, hm⟩ : R) = ⟨(v : F), hv⟩ ^ m :=
      Subtype.ext (by simp)
    rw [heq, map_pow, hφ]; simp
  | negSucc m =>
    have hm : (v : F) ^ Int.negSucc m ∈ R :=
      laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v (Int.negSucc m))
    have heq : (⟨(v : F) ^ Int.negSucc m, hm⟩ : R) = ⟨(v : F)⁻¹, hvInv⟩ ^ (m + 1) :=
      Subtype.ext (by simp [zpow_negSucc, inv_pow])
    rw [heq, map_pow, hinv, zpow_negSucc, inv_pow]

/-- A linear map with all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
def IsLaurentMap {α β : Type*} [DecidableEq α] (v : Fˣ)
    (f : (α → F) →ₗ[F] (β → F)) : Prop :=
  HasMatEntries (laurentSubring v) f

end MatrixSubring

section ModHomAlg

variable {F : Type*} [Field F] {v : Fˣ}

/-- Zero module homomorphism. -/
def g2ModHomZero (M N : G2WeightMod F v) : G2ModHom M N where
  toFun := 0
  map_wt _ _ h := (h rfl).elim
  map_E _ := by simp
  map_F _ := by simp

/-- Sum of module homomorphisms. -/
def g2ModHomAdd {M N : G2WeightMod F v} (f g : G2ModHom M N) : G2ModHom M N where
  toFun := f.toFun + g.toFun
  map_wt a b h := by
    rw [LinearMap.add_apply, Pi.add_apply] at h
    by_cases hf : f.toFun (Pi.single a 1) b = 0
    · rw [hf, zero_add] at h; exact g.map_wt a b h
    · exact f.map_wt a b hf
  map_E i := by rw [LinearMap.add_comp, LinearMap.comp_add, f.map_E i, g.map_E i]
  map_F i := by rw [LinearMap.add_comp, LinearMap.comp_add, f.map_F i, g.map_F i]

/-- Difference of module homomorphisms. -/
def g2ModHomSub {M N : G2WeightMod F v} (f g : G2ModHom M N) : G2ModHom M N where
  toFun := f.toFun - g.toFun
  map_wt a b h := by
    rw [LinearMap.sub_apply, Pi.sub_apply] at h
    by_cases hf : f.toFun (Pi.single a 1) b = 0
    · rw [hf, zero_sub, neg_ne_zero] at h; exact g.map_wt a b h
    · exact f.map_wt a b hf
  map_E i := by rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_E i, g.map_E i]
  map_F i := by rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_F i, g.map_F i]

/-- Scalar multiple of a module homomorphism. -/
def g2ModHomSmul {M N : G2WeightMod F v} (c : F) (f : G2ModHom M N) : G2ModHom M N where
  toFun := c • f.toFun
  map_wt a b h := by
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
    exact f.map_wt a b (right_ne_zero_of_mul h)
  map_E i := by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_E i]
  map_F i := by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_F i]

end ModHomAlg

end G2Quantum

end CategoryTheory
