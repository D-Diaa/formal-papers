module

public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import PaperLib.Combinatorics.MatroidHodge.FanProd

import PaperLib.Combinatorics.MatroidHodge.BivarModel
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Primitive Lefschetz String Basis and Kähler Künneth Theorem

Proves the **Kähler Künneth theorem** (`GradedAlgebra.satisfiesKahlerPackage_prod`): if two
balanced simplicial fans satisfy the Kähler package at degree-`1` classes `h₁` and `h₂`, then
their Cartesian product satisfies the Kähler package at `prodClass h₁ h₂`.

The proof constructs an orthogonal primitive Lefschetz string basis (`PrimitiveStringData`) for
each factor and reduces the product to a direct sum of bivariate truncated polynomial models
from `BivarModel`.
-/

namespace GradedAlgebra

/-! ### 3. Primitive Lefschetz String Basis and Kähler Künneth Theorem -/

section KahlerKunneth

open scoped DirectSum TensorProduct

private lemma sum_filter_eq_zero_of_graded {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] [Fintype ι]
    (deg : ι → ℕ) (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 (deg i))
    {k : ℕ} (hk : (∑ i : ι, f i) ∈ 𝒜 k) {m : ℕ} (hm : m ≠ k) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ deg i = m), f i = 0 := by
  have hdec : DirectSum.decomposeAddEquiv 𝒜 (∑ i : ι, f i) =
      ∑ i : ι, DirectSum.decomposeAddEquiv 𝒜 (f i) :=
    map_sum (DirectSum.decomposeAddEquiv 𝒜) f Finset.univ
  have hval := congrArg (fun z : DirectSum ℕ (fun i ↦ 𝒜 i) ↦ (z m : A)) hdec
  change ((DirectSum.decompose 𝒜 (∑ i : ι, f i) m : 𝒜 m) : A) =
    (((∑ i : ι, DirectSum.decompose 𝒜 (f i)) m : 𝒜 m) : A) at hval
  rw [DirectSum.decompose_of_mem_ne 𝒜 hk hm.symm] at hval
  change (0 : A) = (((∑ i : ι, DirectSum.decompose 𝒜 (f i)) m : 𝒜 m) : A) at hval
  rw [DirectSum.sum_apply, Submodule.coe_sum] at hval
  have hterm : ∑ i : ι, ((DirectSum.decompose 𝒜 (f i) m : 𝒜 m) : A) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ deg i = m), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : deg i = m
    · simp only [h, ↓reduceIte]
      have hfm : f i ∈ 𝒜 m := h ▸ hf i
      rw [DirectSum.decompose_of_mem_same 𝒜 hfm]
    · simp only [h, ↓reduceIte]
      rw [DirectSum.decompose_of_mem_ne 𝒜 (hf i) h]
  exact hterm.symm.trans hval.symm

/-- Primitive Lefschetz string basis data for a finite-dimensional Kähler `ℝ`-algebra. -/
private structure PrimitiveStringData {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] (d : ℕ) (deg : 𝒜 d →ₗ[ℝ] ℝ)
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) where
  PrimIdx : Type
  [fintypePrim : Fintype PrimIdx]
  [decEqPrim : DecidableEq PrimIdx]
  primDeg : PrimIdx → ℕ
  primDeg_le : ∀ s : PrimIdx, 2 * primDeg s ≤ d
  primWeight : PrimIdx → ℝ
  primWeight_pos : ∀ s : PrimIdx, 0 < primWeight s
  strElem : (s : PrimIdx) → Fin (d - 2 * primDeg s + 1) → A
  strElem_mem : ∀ (s : PrimIdx) (r : Fin (d - 2 * primDeg s + 1)),
    strElem s r ∈ 𝒜 (primDeg s + r.1)
  mul_strElem : ∀ (s : PrimIdx) (r : Fin (d - 2 * primDeg s + 1)),
    ℓ * strElem s r =
      if h : r.1 < d - 2 * primDeg s then strElem s ⟨r.1 + 1, by omega⟩ else 0
  deg_strElem_mul : ∀ (s₁ s₂ : PrimIdx)
    (r₁ : Fin (d - 2 * primDeg s₁ + 1)) (r₂ : Fin (d - 2 * primDeg s₂ + 1))
    (hsum : (primDeg s₁ + r₁.1) + (primDeg s₂ + r₂.1) = d),
    deg ⟨strElem s₁ r₁ * strElem s₂ r₂,
      Eq.mp (congrArg (fun n ↦ strElem s₁ r₁ * strElem s₂ r₂ ∈ 𝒜 n) hsum)
        (SetLike.GradedMul.mul_mem (strElem_mem s₁ r₁) (strElem_mem s₂ r₂))⟩ =
      if s₁ = s₂ then (-1 : ℝ) ^ primDeg s₁ * primWeight s₁ else 0
  strBasis : Module.Basis (Σ s : PrimIdx, Fin (d - 2 * primDeg s + 1)) ℝ A
  strBasis_apply : ∀ t, strBasis t = strElem t.1 t.2

attribute [local instance] PrimitiveStringData.fintypePrim PrimitiveStringData.decEqPrim

private lemma exists_primitiveStringData {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] (d : ℕ) (deg : 𝒜 d →ₗ[ℝ] ℝ)
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    [∀ k, FiniteDimensional ℝ (𝒜 k)]
    (hvan : ∀ k, d < k → 𝒜 k = ⊥)
    (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) :
    Nonempty (PrimitiveStringData 𝒜 d deg hℓ) := by
  classical
  have h2p : ∀ p : Fin (d / 2 + 1), 2 * p.1 ≤ d := fun p ↦ by omega
  have horth : ∀ p : Fin (d / 2 + 1),
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ p.1))) ℝ
          (kahlerPrimitive 𝒜 d ℓ p.1),
        ((lefschetzBilin 𝒜 d deg hℓ p.1 (h2p p)).restrict
          (kahlerPrimitive 𝒜 d ℓ p.1)).IsOrthoᵢ b :=
    fun p ↦ by
      have hsym : LinearMap.IsSymm ((lefschetzBilin 𝒜 d deg hℓ p.1 (h2p p)).restrict
          (kahlerPrimitive 𝒜 d ℓ p.1)) :=
        ⟨fun x y ↦ (isSymm_lefschetzBilin 𝒜 d deg hℓ p.1 (h2p p)).eq x.1 y.1⟩
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
      exact LinearMap.BilinForm.exists_orthogonal_basis hsym
  let primB : ∀ p : Fin (d / 2 + 1),
      Module.Basis (Fin (Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ p.1))) ℝ
        (kahlerPrimitive 𝒜 d ℓ p.1) := fun p ↦ (horth p).choose
  have hprimB_orth : ∀ (p : Fin (d / 2 + 1)) {i j}, i ≠ j →
      lefschetzBilin 𝒜 d deg hℓ p.1 (h2p p) (primB p i).1 (primB p j).1 = 0 := fun p _ _ hij ↦
    (horth p).choose_spec hij
  let PrimIdx : Type :=
    Σ p : Fin (d / 2 + 1), Fin (Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ p.1))
  let _ : Fintype PrimIdx := inferInstance
  let primDeg : PrimIdx → ℕ := fun s ↦ s.1.1
  let primWeight : PrimIdx → ℝ := fun s ↦
    (-1 : ℝ) ^ s.1.1 *
      lefschetzBilin 𝒜 d deg hℓ s.1.1 (h2p s.1) (primB s.1 s.2).1 (primB s.1 s.2).1
  have hprimWeight_pos : ∀ s : PrimIdx, 0 < primWeight s := fun s ↦ by
    have hne : ((primB s.1 s.2 : kahlerPrimitive 𝒜 d ℓ s.1.1) : 𝒜 s.1.1) ≠ 0 := fun h0 ↦
      (primB s.1).ne_zero s.2 (Subtype.ext h0)
    exact hKP.2.2 s.1.1 (h2p s.1) (primB s.1 s.2).1 (primB s.1 s.2).2 hne
  let strElem : (s : PrimIdx) → Fin (d - 2 * primDeg s + 1) → A :=
    fun s r ↦ ℓ ^ r.1 * ((primB s.1 s.2 : kahlerPrimitive 𝒜 d ℓ s.1.1) : 𝒜 s.1.1).1
  have hstrElem_mem : ∀ (s : PrimIdx) (r : Fin (d - 2 * primDeg s + 1)),
      strElem s r ∈ 𝒜 (primDeg s + r.1) := fun s r ↦ by
    have hm := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ r.1) (primB s.1 s.2).1.2
    rwa [Nat.add_comm] at hm
  have hmul_strElem : ∀ (s : PrimIdx) (r : Fin (d - 2 * primDeg s + 1)),
      ℓ * strElem s r =
        if h : r.1 < d - 2 * primDeg s then strElem s ⟨r.1 + 1, by omega⟩ else 0 := fun s r ↦ by
    dsimp only [strElem]
    rw [← mul_assoc, ← pow_succ']
    by_cases hlt : r.1 < d - 2 * primDeg s
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      have heq : r.1 + 1 = d - 2 * s.1.1 + 1 := by
        have := Nat.lt_succ_iff.mp r.2; dsimp [primDeg] at hlt; omega
      rw [heq]
      exact (mem_kahlerPrimitive_iff 𝒜 d).mp (primB s.1 s.2).2
  have hdeg_strElem_mul : ∀ (s₁ s₂ : PrimIdx)
      (r₁ : Fin (d - 2 * primDeg s₁ + 1)) (r₂ : Fin (d - 2 * primDeg s₂ + 1))
      (hsum : (primDeg s₁ + r₁.1) + (primDeg s₂ + r₂.1) = d),
      deg ⟨strElem s₁ r₁ * strElem s₂ r₂,
        Eq.mp (congrArg (fun n ↦ strElem s₁ r₁ * strElem s₂ r₂ ∈ 𝒜 n) hsum)
          (SetLike.GradedMul.mul_mem (hstrElem_mem s₁ r₁) (hstrElem_mem s₂ r₂))⟩ =
        if s₁ = s₂ then (-1 : ℝ) ^ primDeg s₁ * primWeight s₁ else 0 := by
    intro s₁ s₂ r₁ r₂ hsum
    have hprod : strElem s₁ r₁ * strElem s₂ r₂ =
        ℓ ^ (r₁.1 + r₂.1) * ((primB s₁.1 s₁.2).1.1 * (primB s₂.1 s₂.2).1.1) := by
      dsimp only [strElem]; rw [pow_add]; ring
    by_cases hp : s₁.1 = s₂.1
    · rcases s₁ with ⟨p₁, i₁⟩; rcases s₂ with ⟨p₂, i₂⟩
      dsimp only at hp; subst hp
      have hexp : r₁.1 + r₂.1 = d - 2 * p₁.1 := by dsimp [primDeg] at hsum; omega
      have heq_sub : (⟨strElem ⟨p₁, i₁⟩ r₁ * strElem ⟨p₁, i₂⟩ r₂,
            Eq.mp (congrArg (fun n ↦ strElem ⟨p₁, i₁⟩ r₁ * strElem ⟨p₁, i₂⟩ r₂ ∈ 𝒜 n) hsum)
              (SetLike.GradedMul.mul_mem (hstrElem_mem ⟨p₁, i₁⟩ r₁)
                (hstrElem_mem ⟨p₁, i₂⟩ r₂))⟩ : 𝒜 d) =
          ⟨ℓ ^ (d - 2 * p₁.1) * ((primB p₁ i₁).1.1 * (primB p₁ i₂).1.1),
            pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (h2p p₁) (primB p₁ i₁).1.2 (primB p₁ i₂).1.2⟩ := by
        apply Subtype.ext; change strElem ⟨p₁, i₁⟩ r₁ * strElem ⟨p₁, i₂⟩ r₂ = _
        rw [hprod, hexp]
      rw [heq_sub]
      change lefschetzBilin 𝒜 d deg hℓ p₁.1 (h2p p₁) (primB p₁ i₁).1 (primB p₁ i₂).1 = _
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, primWeight, primDeg]
        have hsq : (-1 : ℝ) ^ p₁.1 * (-1 : ℝ) ^ p₁.1 = 1 := by rw [← mul_pow]; norm_num
        calc lefschetzBilin 𝒜 d deg hℓ p₁.1 (h2p p₁) (primB p₁ i₁).1 (primB p₁ i₁).1
            = ((-1 : ℝ) ^ p₁.1 * (-1 : ℝ) ^ p₁.1) *
              lefschetzBilin 𝒜 d deg hℓ p₁.1 (h2p p₁) (primB p₁ i₁).1 (primB p₁ i₁).1 := by
                rw [hsq, one_mul]
          _ = _ := by ring
      · have hne : (⟨p₁, i₁⟩ : PrimIdx) ≠ ⟨p₁, i₂⟩ := fun h ↦ hi (by simpa using h)
        simp only [hne, ↓reduceIte]
        exact hprimB_orth p₁ hi
    · have hne : s₁ ≠ s₂ := fun h ↦ hp (congrArg Sigma.fst h)
      simp only [hne, ↓reduceIte]
      have hne_val : s₁.1.1 ≠ s₂.1.1 := fun h ↦ hp (Fin.ext h)
      have hzero : strElem s₁ r₁ * strElem s₂ r₂ = 0 := by
        rw [hprod]
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 := h2p s₁.1
          have h2 := h2p s₂.1
          have hge : d - 2 * s₂.1.1 + 1 ≤ r₁.1 + r₂.1 := by dsimp only [primDeg] at hsum; omega
          have hpow : ℓ ^ (r₁.1 + r₂.1) * (primB s₂.1 s₂.2).1.1 = 0 := by
            have hsp : r₁.1 + r₂.1 = (r₁.1 + r₂.1 - (d - 2 * s₂.1.1 + 1)) +
                (d - 2 * s₂.1.1 + 1) := by omega
            rw [hsp, pow_add, mul_assoc, (mem_kahlerPrimitive_iff 𝒜 d).mp (primB s₂.1 s₂.2).2,
              mul_zero]
          calc ℓ ^ (r₁.1 + r₂.1) * ((primB s₁.1 s₁.2).1.1 * (primB s₂.1 s₂.2).1.1)
              = (primB s₁.1 s₁.2).1.1 * (ℓ ^ (r₁.1 + r₂.1) * (primB s₂.1 s₂.2).1.1) := by ring
            _ = 0 := by rw [hpow, mul_zero]
        · have h1 := h2p s₁.1
          have h2 := h2p s₂.1
          have hge : d - 2 * s₁.1.1 + 1 ≤ r₁.1 + r₂.1 := by dsimp only [primDeg] at hsum; omega
          have hpow : ℓ ^ (r₁.1 + r₂.1) * (primB s₁.1 s₁.2).1.1 = 0 := by
            have hsp : r₁.1 + r₂.1 = (r₁.1 + r₂.1 - (d - 2 * s₁.1.1 + 1)) +
                (d - 2 * s₁.1.1 + 1) := by omega
            rw [hsp, pow_add, mul_assoc, (mem_kahlerPrimitive_iff 𝒜 d).mp (primB s₁.1 s₁.2).2,
              mul_zero]
          calc ℓ ^ (r₁.1 + r₂.1) * ((primB s₁.1 s₁.2).1.1 * (primB s₂.1 s₂.2).1.1)
              = (ℓ ^ (r₁.1 + r₂.1) * (primB s₁.1 s₁.2).1.1) * (primB s₂.1 s₂.2).1.1 := by ring
            _ = 0 := by rw [hpow, zero_mul]
      have hsub0 : (⟨strElem s₁ r₁ * strElem s₂ r₂,
          Eq.mp (congrArg (fun n ↦ strElem s₁ r₁ * strElem s₂ r₂ ∈ 𝒜 n) hsum)
            (SetLike.GradedMul.mul_mem (hstrElem_mem s₁ r₁) (hstrElem_mem s₂ r₂))⟩ : 𝒜 d) =
          0 := Subtype.ext hzero
      rw [hsub0, map_zero]
  let StrIdx : Type := Σ s : PrimIdx, Fin (d - 2 * primDeg s + 1)
  let _ : Fintype StrIdx := inferInstance
  let strVec : StrIdx → A := fun t ↦ strElem t.1 t.2
  have hli : LinearIndependent ℝ strVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    set k : ℕ := primDeg t₀.1 + t₀.2.1
    set S : Finset StrIdx :=
      Finset.univ.filter (fun t : StrIdx ↦ primDeg t.1 + t.2.1 = k)
    have hdeg0 : ∑ t ∈ S, c t • strVec t = 0 :=
      sum_filter_eq_zero_of_graded 𝒜 (fun t : StrIdx ↦ primDeg t.1 + t.2.1)
        (fun t ↦ c t • strVec t) (fun t ↦ (𝒜 _).smul_mem (c t) (hstrElem_mem t.1 t.2))
        (by rw [hc]; exact (𝒜 (k + 1)).zero_mem) (Nat.ne_of_lt (Nat.lt_succ_self k))
    have ht₀_le : t₀.2.1 ≤ d - 2 * primDeg t₀.1 := Nat.lt_succ_iff.mp t₀.2.2
    let r₀' : Fin (d - 2 * primDeg t₀.1 + 1) := ⟨d - 2 * primDeg t₀.1 - t₀.2.1, by omega⟩
    have hsum_k : k + (primDeg t₀.1 + r₀'.1) = d := by
      have hp := h2p t₀.1.1
      change (t₀.1.1.1 + t₀.2.1) + (t₀.1.1.1 + (d - 2 * t₀.1.1.1 - t₀.2.1)) = d
      have hle' : t₀.2.1 ≤ d - 2 * t₀.1.1.1 := ht₀_le
      omega
    let term : { t : StrIdx // t ∈ S } → 𝒜 d := fun x ↦
      have htk : primDeg x.1.1 + x.1.2.1 = k := (Finset.mem_filter.mp x.2).2
      ⟨c x.1 • (strVec x.1 * strElem t₀.1 r₀'),
        (𝒜 d).smul_mem (c x.1) (by
          have hmem := SetLike.GradedMul.mul_mem (hstrElem_mem x.1.1 x.1.2)
            (hstrElem_mem t₀.1 r₀')
          rwa [htk, hsum_k] at hmem)⟩
    have hsum_sub : ∑ x ∈ S.attach, term x = (0 : 𝒜 d) := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have h1 : ∑ x ∈ S.attach, (term x : A) =
          ∑ t ∈ S, c t • (strVec t * strElem t₀.1 r₀') :=
        Finset.sum_attach S (fun t ↦ c t • (strVec t * strElem t₀.1 r₀'))
      rw [h1]
      calc ∑ t ∈ S, c t • (strVec t * strElem t₀.1 r₀')
          = ∑ t ∈ S, (c t • strVec t) * strElem t₀.1 r₀' :=
            Finset.sum_congr rfl fun t _ ↦ (smul_mul_assoc _ _ _).symm
        _ = (∑ t ∈ S, c t • strVec t) * strElem t₀.1 r₀' := (Finset.sum_mul ..).symm
        _ = 0 := by rw [hdeg0, zero_mul]
    have hdeg_zero : ∑ x ∈ S.attach, deg (term x) = 0 := by
      rw [← map_sum, hsum_sub, map_zero]
    have ht₀_mem : t₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, rfl⟩
    have hdeg_single : ∑ x ∈ S.attach, deg (term x) =
        c t₀ * ((-1 : ℝ) ^ primDeg t₀.1 * primWeight t₀.1) := by
      rw [Finset.sum_eq_single (⟨t₀, ht₀_mem⟩ : { t : StrIdx // t ∈ S })]
      · have hsum_t₀ : (primDeg t₀.1 + t₀.2.1) + (primDeg t₀.1 + r₀'.1) = d := hsum_k
        have hsm : term ⟨t₀, ht₀_mem⟩ = c t₀ • ⟨strElem t₀.1 t₀.2 * strElem t₀.1 r₀',
            Eq.mp (congrArg (fun n ↦ strElem t₀.1 t₀.2 * strElem t₀.1 r₀' ∈ 𝒜 n) hsum_t₀)
              (SetLike.GradedMul.mul_mem (hstrElem_mem t₀.1 t₀.2)
                (hstrElem_mem t₀.1 r₀'))⟩ := rfl
        rw [hsm, map_smul, smul_eq_mul, hdeg_strElem_mul t₀.1 t₀.1 t₀.2 r₀' hsum_t₀]
        simp only [↓reduceIte]
      · intro x _ hne
        have htk : primDeg x.1.1 + x.1.2.1 = k := (Finset.mem_filter.mp x.2).2
        have hsum_x : (primDeg x.1.1 + x.1.2.1) + (primDeg t₀.1 + r₀'.1) = d := by
          rw [htk]; exact hsum_k
        have hne1 : x.1.1 ≠ t₀.1 := by
          intro h1
          apply hne
          apply Subtype.ext
          rcases x with ⟨⟨s, r⟩, hxS⟩
          rcases t₀ with ⟨s₀, r₀⟩
          dsimp only at h1 htk
          subst h1
          have hr : r.1 = r₀.1 := by
            have hk_eq : primDeg s + r.1 = primDeg s + r₀.1 := htk
            omega
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
        have hsm : term x = c x.1 • ⟨strElem x.1.1 x.1.2 * strElem t₀.1 r₀',
            Eq.mp (congrArg (fun n ↦ strElem x.1.1 x.1.2 * strElem t₀.1 r₀' ∈ 𝒜 n) hsum_x)
              (SetLike.GradedMul.mul_mem (hstrElem_mem x.1.1 x.1.2)
                (hstrElem_mem t₀.1 r₀'))⟩ := rfl
        rw [hsm, map_smul, smul_eq_mul, hdeg_strElem_mul x.1.1 t₀.1 x.1.2 r₀' hsum_x]
        simp only [hne1, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_attach S ⟨t₀, ht₀_mem⟩) hnot
    rw [hdeg_single] at hdeg_zero
    have hcoeff_ne : (-1 : ℝ) ^ primDeg t₀.1 * primWeight t₀.1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (hprimWeight_pos t₀.1))
    exact (mul_eq_zero.mp hdeg_zero).resolve_right hcoeff_ne
  have hmul_span : ∀ z ∈ Submodule.span ℝ (Set.range strVec),
      ℓ * z ∈ Submodule.span ℝ (Set.range strVec) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨t, rfl⟩
      change ℓ * strElem t.1 t.2 ∈ _
      rw [hmul_strElem]
      split_ifs with hlt
      · exact Submodule.subset_span ⟨⟨t.1, ⟨t.2.1 + 1, by omega⟩⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  have hmul_pow_span : ∀ (n : ℕ) {z : A}, z ∈ Submodule.span ℝ (Set.range strVec) →
      ℓ ^ n * z ∈ Submodule.span ℝ (Set.range strVec) := by
    intro n
    induction n with
    | zero => intro z hz; rwa [pow_zero, one_mul]
    | succ n ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact hmul_span _ (ih hz)
  have hprim_span : ∀ (p : Fin (d / 2 + 1)) (v : kahlerPrimitive 𝒜 d ℓ p.1),
      ((v : 𝒜 p.1) : A) ∈ Submodule.span ℝ (Set.range strVec) := by
    intro p v
    have hrepr := (primB p).sum_repr v
    have hcoe : ((v : 𝒜 p.1) : A) =
        ∑ i, (primB p).repr v i • strVec ⟨⟨p, i⟩, ⟨0, by omega⟩⟩ := by
      have h1 := congrArg (fun w : kahlerPrimitive 𝒜 d ℓ p.1 ↦ ((w : 𝒜 p.1) : A)) hrepr
      rw [Submodule.coe_sum, Submodule.coe_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((primB p).repr v i • (primB p i : 𝒜 p.1) : A) =
        (primB p).repr v i • (ℓ ^ 0 * ((primB p i : 𝒜 p.1) : A))
      rw [pow_zero, one_mul]
    rw [hcoe]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨p, i⟩, ⟨0, by omega⟩⟩, rfl⟩)
  have hspan_le_half : ∀ (k : ℕ), 2 * k ≤ d → ∀ x ∈ 𝒜 k,
      x ∈ Submodule.span ℝ (Set.range strVec) := by
    intro k
    induction k with
    | zero =>
      intro hk x hx
      have hp0 : kahlerPrimitive 𝒜 d ℓ 0 = ⊤ :=
        kahlerPrimitive_zero_eq_top 𝒜 d (hvan (d + 1) (Nat.lt_succ_self d)) hℓ
      have hmem : (⟨x, hx⟩ : 𝒜 0) ∈ kahlerPrimitive 𝒜 d ℓ 0 := by rw [hp0]; trivial
      exact hprim_span ⟨0, by omega⟩ ⟨⟨x, hx⟩, hmem⟩
    | succ m ih =>
      intro hk x hx
      have hcompl := isCompl_map_mul_kahlerPrimitive 𝒜 d hKP.2.1 (Nat.succ_pos m) hk
      have hsup : (⟨x, hx⟩ : 𝒜 (m + 1)) ∈
          LinearMap.range (lefschetzPredMap 𝒜 hℓ (Nat.succ_pos m)) ⊔
          kahlerPrimitive 𝒜 d ℓ (m + 1) := by
        rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup
      obtain ⟨y, rfl⟩ := hu
      have hx_eq : x = ℓ * y.1 + v.1 := by
        have := congrArg Subtype.val huv
        simpa [coe_lefschetzPredMap_apply] using this.symm
      rw [hx_eq]
      exact Submodule.add_mem _ (hmul_span _ (ih (by omega) y.1 y.2))
        (hprim_span ⟨m + 1, by omega⟩ ⟨v, hv⟩)
  have hspan_piece : ∀ (k : ℕ) (x : A), x ∈ 𝒜 k →
      x ∈ Submodule.span ℝ (Set.range strVec) := by
    intro k x hx
    by_cases hgt : d < k
    · rw [hvan k hgt, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    · by_cases hhalf : 2 * k ≤ d
      · exact hspan_le_half k hhalf x hx
      · have hj : 2 * (d - k) ≤ d := by omega
        have hdk : d - (d - k) = k := by omega
        obtain ⟨y, hy⟩ := (hKP.2.1 (d - k) hj).2 ⟨x, hdk.symm ▸ hx⟩
        have hx_eq : x = ℓ ^ (d - 2 * (d - k)) * y.1 := by
          have := congrArg Subtype.val hy
          simpa [coe_lefschetzMap_apply] using this.symm
        rw [hx_eq]
        exact hmul_pow_span (d - 2 * (d - k)) (hspan_le_half (d - k) hj y.1 y.2)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range strVec) := by
    intro a _
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact Submodule.sum_mem _ fun i _ ↦ hspan_piece i _ (DirectSum.decompose 𝒜 a i).2
  exact ⟨{
    PrimIdx := PrimIdx
    primDeg := primDeg
    primDeg_le := fun s ↦ h2p s.1
    primWeight := primWeight
    primWeight_pos := hprimWeight_pos
    strElem := strElem
    strElem_mem := hstrElem_mem
    mul_strElem := hmul_strElem
    deg_strElem_mul := hdeg_strElem_mul
    strBasis := Module.Basis.mk hli hspan
    strBasis_apply := fun t ↦ Module.Basis.mk_apply hli hspan t }⟩

section ProdKunnethHelpers

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
variable {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
variable [GradedAlgebra S₁.piece] [GradedAlgebra S₂.piece] [GradedAlgebra (S₁.prod S₂).piece]
variable {hbal₁ : S₁.IsBalanced} {hbal₂ : S₂.IsBalanced}
variable {h₁ : S₁.piece 1} {h₂ : S₂.piece 1}
variable (D₁ : PrimitiveStringData S₁.piece S₁.dim (S₁.balancedDeg hbal₁) h₁.2)
variable (D₂ : PrimitiveStringData S₂.piece S₂.dim (S₂.balancedDeg hbal₂) h₂.2)

private abbrev ProdStrIdx₁ : Type :=
  Σ s : D₁.PrimIdx, Fin (S₁.dim - 2 * D₁.primDeg s + 1)

private abbrev ProdStrIdx₂ : Type :=
  Σ s : D₂.PrimIdx, Fin (S₂.dim - 2 * D₂.primDeg s + 1)

private noncomputable def prodStrBasis :
    Module.Basis (ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) ℝ (S₁.prod S₂).ChowRing :=
  (D₁.strBasis.tensorProduct D₂.strBasis).map
    (SimplicialFan.prodTensorEquiv S₁ S₂).toLinearEquiv

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodStrBasis_apply (t₁ : ProdStrIdx₁ D₁) (t₂ : ProdStrIdx₂ D₂) :
    prodStrBasis D₁ D₂ (t₁, t₂) =
      SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2) *
        SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2) := by
  simp only [prodStrBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
    AlgEquiv.toLinearEquiv_apply, SimplicialFan.prodTensorEquiv_tmul,
    D₁.strBasis_apply, D₂.strBasis_apply]

private abbrev prodBDeg (t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) : ℕ :=
  (D₁.primDeg t.1.1 + t.1.2.1) + (D₂.primDeg t.2.1 + t.2.2.1)

private abbrev prodA (σ : D₁.PrimIdx × D₂.PrimIdx) : ℕ :=
  S₁.dim - 2 * D₁.primDeg σ.1

private abbrev prodB (σ : D₁.PrimIdx × D₂.PrimIdx) : ℕ :=
  S₂.dim - 2 * D₂.primDeg σ.2

private abbrev prodShift (σ : D₁.PrimIdx × D₂.PrimIdx) : ℕ :=
  D₁.primDeg σ.1 + D₂.primDeg σ.2

private abbrev prodW (σ : D₁.PrimIdx × D₂.PrimIdx) : ℝ :=
  D₁.primWeight σ.1 * D₂.primWeight σ.2

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodStrBasis_mem (t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) :
    prodStrBasis D₁ D₂ t ∈ (S₁.prod S₂).piece (prodBDeg D₁ D₂ t) := by
  rcases t with ⟨t₁, t₂⟩
  rw [prodStrBasis_apply]
  exact SetLike.GradedMul.mul_mem
    (SimplicialFan.prodInlHom_mem_piece S₁ S₂ (D₁.strElem_mem t₁.1 t₁.2))
    (SimplicialFan.prodInrHom_mem_piece S₁ S₂ (D₂.strElem_mem t₂.1 t₂.2))

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodAB_shift (σ : D₁.PrimIdx × D₂.PrimIdx) :
    prodA D₁ D₂ σ + prodB D₁ D₂ σ + 2 * prodShift D₁ D₂ σ = (S₁.prod S₂).dim := by
  have h1 := D₁.primDeg_le σ.1
  have h2 := D₂.primDeg_le σ.2
  change (S₁.dim - 2 * D₁.primDeg σ.1) + (S₂.dim - 2 * D₂.primDeg σ.2) +
    2 * (D₁.primDeg σ.1 + D₂.primDeg σ.2) = S₁.dim + S₂.dim
  omega

private noncomputable def prodBlockProj (σ : D₁.PrimIdx × D₂.PrimIdx) :
    (S₁.prod S₂).ChowRing →ₗ[ℝ] BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) where
  toFun x p := (prodStrBasis D₁ D₂).repr x (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
  map_add' x y := by ext p; simp [map_add]
  map_smul' c x := by ext p; simp [map_smul]

private noncomputable def prodBlockInj (σ : D₁.PrimIdx × D₂.PrimIdx) :
    BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) →ₗ[ℝ] (S₁.prod S₂).ChowRing where
  toFun u := ∑ p : Fin (S₁.dim - 2 * D₁.primDeg σ.1 + 1) × Fin (S₂.dim - 2 * D₂.primDeg σ.2 + 1),
    u p • prodStrBasis D₁ D₂ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_sum (x : (S₁.prod S₂).ChowRing) :
    x = ∑ σ : D₁.PrimIdx × D₂.PrimIdx,
      prodBlockInj D₁ D₂ σ (prodBlockProj D₁ D₂ σ x) := by
  conv_lhs => rw [← (prodStrBasis D₁ D₂).sum_repr x]
  change ∑ t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂,
      (prodStrBasis D₁ D₂).repr x t • prodStrBasis D₁ D₂ t =
    ∑ σ : D₁.PrimIdx × D₂.PrimIdx,
      ∑ p : Fin (S₁.dim - 2 * D₁.primDeg σ.1 + 1) × Fin (S₂.dim - 2 * D₂.primDeg σ.2 + 1),
        (prodStrBasis D₁ D₂).repr x (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) •
          prodStrBasis D₁ D₂ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_proj_inj (σ τ : D₁.PrimIdx × D₂.PrimIdx)
    (u : BivarSpace (prodA D₁ D₂ τ) (prodB D₁ D₂ τ)) :
    prodBlockProj D₁ D₂ σ (prodBlockInj D₁ D₂ τ u) =
      if h : σ = τ then h ▸ u else 0 := by
  ext p
  change (prodStrBasis D₁ D₂).repr
      (∑ q : Fin (S₁.dim - 2 * D₁.primDeg τ.1 + 1) × Fin (S₂.dim - 2 * D₂.primDeg τ.2 + 1),
        u q • prodStrBasis D₁ D₂ (⟨τ.1, q.1⟩, ⟨τ.2, q.2⟩))
      (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) = _
  rw [map_sum, Finset.sum_apply']
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hne : ((⟨σ.1, q.1⟩, ⟨σ.2, q.2⟩) : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) ≠
          (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) := by
        intro heq; apply hqp
        have hp := Prod.mk.inj heq
        exact Prod.ext (eq_of_heq (Sigma.mk.inj hp.1).2) (eq_of_heq (Sigma.mk.inj hp.2).2)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  · simp only [hστ, ↓reduceDIte, Pi.zero_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : ((⟨τ.1, q.1⟩, ⟨τ.2, q.2⟩) : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) ≠
        (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) := by
      intro heq; apply hστ
      have hp := Prod.mk.inj heq
      exact Prod.ext (Sigma.mk.inj hp.1).1.symm (Sigma.mk.inj hp.2).1.symm
    simp [hne]

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_eq_zero_of_proj {x : (S₁.prod S₂).ChowRing}
    (hx : ∀ σ, prodBlockProj D₁ D₂ σ x = 0) : x = 0 := by
  rw [prodBlock_sum D₁ D₂ x]
  exact Finset.sum_eq_zero fun σ _ ↦ by rw [hx σ, map_zero]

private lemma prodBlock_repr_eq_zero_of_ne {k : ℕ} {x : (S₁.prod S₂).ChowRing}
    (hx : x ∈ (S₁.prod S₂).piece k) (t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂)
    (hne : prodBDeg D₁ D₂ t ≠ k) :
    (prodStrBasis D₁ D₂).repr x t = 0 := by
  have hsum0 : ∑ s ∈ Finset.univ.filter
      (fun s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂ ↦ prodBDeg D₁ D₂ s = prodBDeg D₁ D₂ t),
      (prodStrBasis D₁ D₂).repr x s • prodStrBasis D₁ D₂ s = 0 := by
    have hx' : (∑ s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂,
        (prodStrBasis D₁ D₂).repr x s • prodStrBasis D₁ D₂ s) ∈ (S₁.prod S₂).piece k := by
      rwa [(prodStrBasis D₁ D₂).sum_repr]
    exact sum_filter_eq_zero_of_graded (S₁.prod S₂).piece (prodBDeg D₁ D₂)
      (fun s ↦ (prodStrBasis D₁ D₂).repr x s • prodStrBasis D₁ D₂ s)
      (fun s ↦ ((S₁.prod S₂).piece _).smul_mem _ (prodStrBasis_mem D₁ D₂ s)) hx' hne
  have h1 := congrArg (fun z ↦ (prodStrBasis D₁ D₂).repr z t) hsum0
  rw [map_zero, map_sum, Finset.sum_apply'] at h1
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.zero_apply] at h1
  rw [Finset.sum_eq_single t] at h1
  · simpa using h1
  · intro s _ hst; simp [hst]
  · intro hnot
    have ht : t ∈ Finset.univ.filter
        (fun s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂ ↦ prodBDeg D₁ D₂ s = prodBDeg D₁ D₂ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
    exact absurd ht hnot

private lemma prodBlock_proj_mem_piece {k : ℕ} {x : (S₁.prod S₂).ChowRing}
    (hx : x ∈ (S₁.prod S₂).piece k) (σ : D₁.PrimIdx × D₂.PrimIdx) :
    (k < prodShift D₁ D₂ σ → prodBlockProj D₁ D₂ σ x = 0) ∧
    (prodShift D₁ D₂ σ ≤ k →
      prodBlockProj D₁ D₂ σ x ∈
        bivarPiece (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) (k - prodShift D₁ D₂ σ)) := by
  constructor
  · intro hlt; ext p
    exact prodBlock_repr_eq_zero_of_ne D₁ D₂ hx (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
      (by dsimp only [prodShift, prodBDeg] at hlt ⊢; omega)
  · intro hle p hp
    exact prodBlock_repr_eq_zero_of_ne D₁ D₂ hx (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
      (by dsimp only [prodShift, prodBDeg] at hle hp ⊢; omega)

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_inj_mem_piece (σ : D₁.PrimIdx × D₂.PrimIdx) {j : ℕ}
    {u : BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ)}
    (hu : u ∈ bivarPiece (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) j) :
    prodBlockInj D₁ D₂ σ u ∈ (S₁.prod S₂).piece (prodShift D₁ D₂ σ + j) := by
  change ∑ p : Fin (S₁.dim - 2 * D₁.primDeg σ.1 + 1) × Fin (S₂.dim - 2 * D₂.primDeg σ.2 + 1),
    u p • prodStrBasis D₁ D₂ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) ∈ _
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  by_cases hp : p.1.1 + p.2.1 = j
  · have hdeg : prodBDeg D₁ D₂ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) = prodShift D₁ D₂ σ + j := by
      dsimp only [prodShift, prodBDeg]; omega
    exact ((S₁.prod S₂).piece _).smul_mem _
      (hdeg ▸ prodStrBasis_mem D₁ D₂ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩))
  · rw [hu p hp, zero_smul]; exact Submodule.zero_mem _

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_L_basis (t₁ : ProdStrIdx₁ D₁) (t₂ : ProdStrIdx₂ D₂) :
    (SimplicialFan.prodClass h₁ h₂).1 * prodStrBasis D₁ D₂ (t₁, t₂) =
      (if h : t₁.2.1 < S₁.dim - 2 * D₁.primDeg t₁.1 then
        prodStrBasis D₁ D₂ (⟨t₁.1, ⟨t₁.2.1 + 1, by omega⟩⟩, t₂) else 0) +
      (if h : t₂.2.1 < S₂.dim - 2 * D₂.primDeg t₂.1 then
        prodStrBasis D₁ D₂ (t₁, ⟨t₂.1, ⟨t₂.2.1 + 1, by omega⟩⟩) else 0) := by
  rw [prodStrBasis_apply]
  change (SimplicialFan.prodInlHom S₁ S₂ h₁.1 + SimplicialFan.prodInrHom S₁ S₂ h₂.1) *
    (SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2) *
      SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2)) = _
  rw [add_mul]
  congr 1
  · calc SimplicialFan.prodInlHom S₁ S₂ h₁.1 *
          (SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2) *
            SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2))
        = SimplicialFan.prodInlHom S₁ S₂ (h₁.1 * D₁.strElem t₁.1 t₁.2) *
          SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2) := by
            rw [map_mul, mul_assoc]
      _ = _ := by
          rw [D₁.mul_strElem t₁.1 t₁.2]
          split_ifs with hlt
          · rw [prodStrBasis_apply]
          · rw [map_zero, zero_mul]
  · calc SimplicialFan.prodInrHom S₁ S₂ h₂.1 *
          (SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2) *
            SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2))
        = SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2) *
          SimplicialFan.prodInrHom S₁ S₂ (h₂.1 * D₂.strElem t₂.1 t₂.2) := by
            rw [map_mul]; ring
      _ = _ := by
          rw [D₂.mul_strElem t₂.1 t₂.2]
          split_ifs with hlt
          · rw [prodStrBasis_apply]
          · rw [map_zero, mul_zero]

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_proj_L (σ : D₁.PrimIdx × D₂.PrimIdx) (x : (S₁.prod S₂).ChowRing) :
    prodBlockProj D₁ D₂ σ ((SimplicialFan.prodClass h₁ h₂).1 * x) =
      bivarL (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) (prodBlockProj D₁ D₂ σ x) := by
  rw [← (prodStrBasis D₁ D₂).sum_repr x, Finset.mul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, map_smul]
  congr 1
  rcases t with ⟨t₁, t₂⟩
  rw [prodBlock_L_basis, map_add]
  ext p
  have hp1_le : p.1.1 ≤ S₁.dim - 2 * D₁.primDeg σ.1 := Nat.lt_succ_iff.mp p.1.2
  have hp2_le : p.2.1 ≤ S₂.dim - 2 * D₂.primDeg σ.2 := Nat.lt_succ_iff.mp p.2.2
  simp only [Pi.add_apply, bivarL_apply]
  change (prodStrBasis D₁ D₂).repr
      (if h : t₁.2.1 < S₁.dim - 2 * D₁.primDeg t₁.1 then
        prodStrBasis D₁ D₂ (⟨t₁.1, ⟨t₁.2.1 + 1, by omega⟩⟩, t₂) else 0)
      (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) +
    (prodStrBasis D₁ D₂).repr
      (if h : t₂.2.1 < S₂.dim - 2 * D₂.primDeg t₂.1 then
        prodStrBasis D₁ D₂ (t₁, ⟨t₂.1, ⟨t₂.2.1 + 1, by omega⟩⟩) else 0)
      (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) =
    (if h : 0 < p.1.1 then
      (prodStrBasis D₁ D₂).repr (prodStrBasis D₁ D₂ (t₁, t₂))
        (⟨σ.1, ⟨p.1.1 - 1, by omega⟩⟩, ⟨σ.2, p.2⟩) else 0) +
    (if h : 0 < p.2.1 then
      (prodStrBasis D₁ D₂).repr (prodStrBasis D₁ D₂ (t₁, t₂))
        (⟨σ.1, p.1⟩, ⟨σ.2, ⟨p.2.1 - 1, by omega⟩⟩) else 0)
  congr 1
  · by_cases h1 : t₁.2.1 < S₁.dim - 2 * D₁.primDeg t₁.1
    · simp only [h1, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hp1 : 0 < p.1.1
      · simp only [hp1, ↓reduceDIte]
        by_cases heq : ((⟨t₁.1, ⟨t₁.2.1 + 1, by omega⟩⟩, t₂) :
            ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) = (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
        · have heq' : (t₁, t₂) = (⟨σ.1, ⟨p.1.1 - 1, by omega⟩⟩, ⟨σ.2, p.2⟩) := by
            rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
            have hfst := Prod.mk.inj heq
            have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
            have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
            subst hs1; subst hs2
            have hr1 : r₁.1 + 1 = p.1.1 :=
              congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.1).2)
            have hr2 : r₂ = p.2 := eq_of_heq (Sigma.mk.inj hfst.2).2
            subst hr2
            exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))) rfl
          simp only [heq, heq', ↓reduceIte]
        · have hne' : (t₁, t₂) ≠ (⟨σ.1, ⟨p.1.1 - 1, by omega⟩⟩, ⟨σ.2, p.2⟩) := by
            intro h'; apply heq
            rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
            have hfst := Prod.mk.inj h'
            have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
            have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
            subst hs1; subst hs2
            have hr1 : r₁.1 = p.1.1 - 1 :=
              congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.1).2)
            have hr2 : r₂ = p.2 := eq_of_heq (Sigma.mk.inj hfst.2).2
            subst hr2
            exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))) rfl
          simp only [heq, hne', ↓reduceIte]
      · simp only [hp1, ↓reduceDIte]
        have hne : ((⟨t₁.1, ⟨t₁.2.1 + 1, by omega⟩⟩, t₂) :
            ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) ≠ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) := by
          intro heq
          have hfst := (Prod.mk.inj heq).1
          have hs1 : t₁.1 = σ.1 := (Sigma.mk.inj hfst).1
          rcases t₁ with ⟨s₁, r₁⟩; dsimp only at hs1; subst hs1
          have hr1 : r₁.1 + 1 = p.1.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst).2)
          omega
        simp only [hne, ↓reduceIte]
    · simp only [h1, ↓reduceDIte, map_zero, Finsupp.zero_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hp1 : 0 < p.1.1
      · simp only [hp1, ↓reduceDIte]
        have hne : (t₁, t₂) ≠ (⟨σ.1, ⟨p.1.1 - 1, by omega⟩⟩, ⟨σ.2, p.2⟩) := by
          intro h'
          rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
          have hfst := Prod.mk.inj h'
          have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
          have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
          subst hs1; subst hs2
          have hr1 : r₁.1 = p.1.1 - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.1).2)
          have hp_lt : p.1.1 ≤ S₁.dim - 2 * D₁.primDeg σ.1 := Nat.lt_succ_iff.mp p.1.2
          dsimp only at h1; omega
        simp only [hne, ↓reduceIte]
      · simp only [hp1, ↓reduceDIte]
  · by_cases h2 : t₂.2.1 < S₂.dim - 2 * D₂.primDeg t₂.1
    · simp only [h2, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hp2 : 0 < p.2.1
      · simp only [hp2, ↓reduceDIte]
        by_cases heq : ((t₁, ⟨t₂.1, ⟨t₂.2.1 + 1, by omega⟩⟩) :
            ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) = (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
        · have heq' : (t₁, t₂) = (⟨σ.1, p.1⟩, ⟨σ.2, ⟨p.2.1 - 1, by omega⟩⟩) := by
            rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
            have hfst := Prod.mk.inj heq
            have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
            have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
            subst hs1; subst hs2
            have hr1 : r₁ = p.1 := eq_of_heq (Sigma.mk.inj hfst.1).2
            have hr2 : r₂.1 + 1 = p.2.1 :=
              congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.2).2)
            subst hr1
            exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
          simp only [heq, heq', ↓reduceIte]
        · have hne' : (t₁, t₂) ≠ (⟨σ.1, p.1⟩, ⟨σ.2, ⟨p.2.1 - 1, by omega⟩⟩) := by
            intro h'; apply heq
            rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
            have hfst := Prod.mk.inj h'
            have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
            have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
            subst hs1; subst hs2
            have hr1 : r₁ = p.1 := eq_of_heq (Sigma.mk.inj hfst.1).2
            have hr2 : r₂.1 = p.2.1 - 1 :=
              congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.2).2)
            subst hr1
            exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
          simp only [heq, hne', ↓reduceIte]
      · simp only [hp2, ↓reduceDIte]
        have hne : ((t₁, ⟨t₂.1, ⟨t₂.2.1 + 1, by omega⟩⟩) :
            ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) ≠ (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩) := by
          intro heq
          have hsnd := (Prod.mk.inj heq).2
          have hs2 : t₂.1 = σ.2 := (Sigma.mk.inj hsnd).1
          rcases t₂ with ⟨s₂, r₂⟩; dsimp only at hs2; subst hs2
          have hr2 : r₂.1 + 1 = p.2.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hsnd).2)
          omega
        simp only [hne, ↓reduceIte]
    · simp only [h2, ↓reduceDIte, map_zero, Finsupp.zero_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hp2 : 0 < p.2.1
      · simp only [hp2, ↓reduceDIte]
        have hne : (t₁, t₂) ≠ (⟨σ.1, p.1⟩, ⟨σ.2, ⟨p.2.1 - 1, by omega⟩⟩) := by
          intro h'
          rcases t₁ with ⟨s₁, r₁⟩; rcases t₂ with ⟨s₂, r₂⟩
          have hfst := Prod.mk.inj h'
          have hs1 : s₁ = σ.1 := (Sigma.mk.inj hfst.1).1
          have hs2 : s₂ = σ.2 := (Sigma.mk.inj hfst.2).1
          subst hs1; subst hs2
          have hr2 : r₂.1 = p.2.1 - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hfst.2).2)
          have hp_lt : p.2.1 ≤ S₂.dim - 2 * D₂.primDeg σ.2 := Nat.lt_succ_iff.mp p.2.2
          dsimp only at h2; omega
        simp only [hne, ↓reduceIte]
      · simp only [hp2, ↓reduceDIte]

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_proj_L_pow (m : ℕ) (σ : D₁.PrimIdx × D₂.PrimIdx)
    (x : (S₁.prod S₂).ChowRing) :
    prodBlockProj D₁ D₂ σ ((SimplicialFan.prodClass h₁ h₂).1 ^ m * x) =
      (bivarL (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) ^ m) (prodBlockProj D₁ D₂ σ x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, prodBlock_proj_L, ih, pow_succ']; rfl

omit [GradedAlgebra (S₁.prod S₂).piece] in
private lemma prodBlock_deg_basis_mul (t s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂)
    (hsum : prodBDeg D₁ D₂ t + prodBDeg D₁ D₂ s = (S₁.prod S₂).dim) :
    (S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂)
      ⟨prodStrBasis D₁ D₂ t * prodStrBasis D₁ D₂ s,
        hsum ▸ SetLike.GradedMul.mul_mem
          (prodStrBasis_mem D₁ D₂ t) (prodStrBasis_mem D₁ D₂ s)⟩ =
      if t.1.1 = s.1.1 ∧ t.2.1 = s.2.1 ∧
          t.1.2.1 + s.1.2.1 = S₁.dim - 2 * D₁.primDeg t.1.1 ∧
          t.2.2.1 + s.2.2.1 = S₂.dim - 2 * D₂.primDeg t.2.1 then
        (-1 : ℝ) ^ prodShift D₁ D₂ (t.1.1, t.2.1) * prodW D₁ D₂ (t.1.1, t.2.1)
      else 0 := by
  rcases t with ⟨t₁, t₂⟩; rcases s with ⟨s₁, s₂⟩
  have hmul : prodStrBasis D₁ D₂ (t₁, t₂) * prodStrBasis D₁ D₂ (s₁, s₂) =
      SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2 * D₁.strElem s₁.1 s₁.2) *
      SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2 * D₂.strElem s₂.1 s₂.2) := by
    rw [prodStrBasis_apply, prodStrBasis_apply, map_mul, map_mul]; ring
  set deg₁ := (D₁.primDeg t₁.1 + t₁.2.1) + (D₁.primDeg s₁.1 + s₁.2.1)
  set deg₂ := (D₂.primDeg t₂.1 + t₂.2.1) + (D₂.primDeg s₂.1 + s₂.2.1)
  have hdeg12 : deg₁ + deg₂ = S₁.dim + S₂.dim := by
    change ((D₁.primDeg t₁.1 + t₁.2.1) + (D₂.primDeg t₂.1 + t₂.2.1)) +
      ((D₁.primDeg s₁.1 + s₁.2.1) + (D₂.primDeg s₂.1 + s₂.2.1)) = S₁.dim + S₂.dim at hsum
    omega
  by_cases h1 : deg₁ = S₁.dim
  · have h2 : deg₂ = S₂.dim := by omega
    have hmem₁ : D₁.strElem t₁.1 t₁.2 * D₁.strElem s₁.1 s₁.2 ∈ S₁.piece S₁.dim :=
      Eq.mp (congrArg (fun n ↦ _ ∈ S₁.piece n) h1)
        (SetLike.GradedMul.mul_mem (D₁.strElem_mem t₁.1 t₁.2) (D₁.strElem_mem s₁.1 s₁.2))
    have hmem₂ : D₂.strElem t₂.1 t₂.2 * D₂.strElem s₂.1 s₂.2 ∈ S₂.piece S₂.dim :=
      Eq.mp (congrArg (fun n ↦ _ ∈ S₂.piece n) h2)
        (SetLike.GradedMul.mul_mem (D₂.strElem_mem t₂.1 t₂.2) (D₂.strElem_mem s₂.1 s₂.2))
    have hdeg_mul := SimplicialFan.balancedDeg_prod_mul hbal₁ hbal₂
      ⟨D₁.strElem t₁.1 t₁.2 * D₁.strElem s₁.1 s₁.2, hmem₁⟩
      ⟨D₂.strElem t₂.1 t₂.2 * D₂.strElem s₂.1 s₂.2, hmem₂⟩
    have hsub : (⟨prodStrBasis D₁ D₂ (t₁, t₂) * prodStrBasis D₁ D₂ (s₁, s₂),
          hsum ▸ SetLike.GradedMul.mul_mem
            (prodStrBasis_mem D₁ D₂ (t₁, t₂)) (prodStrBasis_mem D₁ D₂ (s₁, s₂))⟩ :
          (S₁.prod S₂).piece (S₁.prod S₂).dim) =
        ⟨SimplicialFan.prodInlHom S₁ S₂ (D₁.strElem t₁.1 t₁.2 * D₁.strElem s₁.1 s₁.2) *
          SimplicialFan.prodInrHom S₁ S₂ (D₂.strElem t₂.1 t₂.2 * D₂.strElem s₂.1 s₂.2),
          SetLike.GradedMul.mul_mem
            (SimplicialFan.prodInlHom_mem_piece S₁ S₂ hmem₁)
            (SimplicialFan.prodInrHom_mem_piece S₁ S₂ hmem₂)⟩ := Subtype.ext hmul
    rw [hsub, hdeg_mul,
      D₁.deg_strElem_mul t₁.1 s₁.1 t₁.2 s₁.2 h1,
      D₂.deg_strElem_mul t₂.1 s₂.1 t₂.2 s₂.2 h2]
    by_cases hs : t₁.1 = s₁.1 ∧ t₂.1 = s₂.1
    · have hr1 : t₁.2.1 + s₁.2.1 = S₁.dim - 2 * D₁.primDeg t₁.1 := by
        have he := congrArg D₁.primDeg hs.1; omega
      have hr2 : t₂.2.1 + s₂.2.1 = S₂.dim - 2 * D₂.primDeg t₂.1 := by
        have he := congrArg D₂.primDeg hs.2; omega
      simp only [hs.1, hs.2, hr1, hr2, and_self, ↓reduceIte]
      rw [pow_add]; ring
    · have hnot : ¬ (t₁.1 = s₁.1 ∧ t₂.1 = s₂.1 ∧
          t₁.2.1 + s₁.2.1 = S₁.dim - 2 * D₁.primDeg t₁.1 ∧
          t₂.2.1 + s₂.2.1 = S₂.dim - 2 * D₂.primDeg t₂.1) := fun h ↦ hs ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceIte]
      by_cases h1eq : t₁.1 = s₁.1
      · have h2ne : t₂.1 ≠ s₂.1 := fun h2eq ↦ hs ⟨h1eq, h2eq⟩
        simp [h1eq, h2ne]
      · simp [h1eq]
  · have hnot : ¬ (t₁.1 = s₁.1 ∧ t₂.1 = s₂.1 ∧
        t₁.2.1 + s₁.2.1 = S₁.dim - 2 * D₁.primDeg t₁.1 ∧
        t₂.2.1 + s₂.2.1 = S₂.dim - 2 * D₂.primDeg t₂.1) := by
      rintro ⟨he1, _, hr1, _⟩; apply h1
      have hp1 := D₁.primDeg_le t₁.1
      have he1' : D₁.primDeg t₁.1 = D₁.primDeg s₁.1 := congrArg D₁.primDeg he1
      omega
    simp only [hnot, ↓reduceIte]
    have hzero : prodStrBasis D₁ D₂ (t₁, t₂) * prodStrBasis D₁ D₂ (s₁, s₂) = 0 := by
      rw [hmul]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hgt₂ : S₂.dim < deg₂ := by omega
        have hm₂ : D₂.strElem t₂.1 t₂.2 * D₂.strElem s₂.1 s₂.2 ∈ S₂.piece deg₂ :=
          SetLike.GradedMul.mul_mem (D₂.strElem_mem t₂.1 t₂.2) (D₂.strElem_mem s₂.1 s₂.2)
        rw [S₂.piece_eq_bot_of_gt hgt₂, Submodule.mem_bot] at hm₂
        rw [hm₂, map_zero, mul_zero]
      · have hm₁ : D₁.strElem t₁.1 t₁.2 * D₁.strElem s₁.1 s₁.2 ∈ S₁.piece deg₁ :=
          SetLike.GradedMul.mul_mem (D₁.strElem_mem t₁.1 t₁.2) (D₁.strElem_mem s₁.1 s₁.2)
        rw [S₁.piece_eq_bot_of_gt hgt, Submodule.mem_bot] at hm₁
        rw [hm₁, map_zero, zero_mul]
    have hsub0 : (⟨prodStrBasis D₁ D₂ (t₁, t₂) * prodStrBasis D₁ D₂ (s₁, s₂),
          hsum ▸ SetLike.GradedMul.mul_mem
            (prodStrBasis_mem D₁ D₂ (t₁, t₂)) (prodStrBasis_mem D₁ D₂ (s₁, s₂))⟩ :
          (S₁.prod S₂).piece (S₁.prod S₂).dim) = 0 := Subtype.ext hzero
    rw [hsub0, map_zero]

private lemma prodBlock_pair {k : ℕ} (hk : k ≤ (S₁.prod S₂).dim)
    (x : (S₁.prod S₂).piece k) (y : (S₁.prod S₂).piece ((S₁.prod S₂).dim - k)) :
    (S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂)
        ⟨x.1 * y.1, mul_mem_top_of_le (S₁.prod S₂).piece (S₁.prod S₂).dim hk x.2 y.2⟩ =
      ∑ σ : D₁.PrimIdx × D₂.PrimIdx,
        (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
          bivarPair (prodA D₁ D₂ σ) (prodB D₁ D₂ σ)
            (prodBlockProj D₁ D₂ σ x.1) (prodBlockProj D₁ D₂ σ y.1) := by
  set B := prodStrBasis D₁ D₂
  set Sx : Finset (ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) :=
    Finset.univ.filter (fun t ↦ prodBDeg D₁ D₂ t = k)
  set Sy : Finset (ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) :=
    Finset.univ.filter (fun s ↦ prodBDeg D₁ D₂ s = (S₁.prod S₂).dim - k)
  have hx_sum : x.1 = ∑ t ∈ Sx, B.repr x.1 t • B t := by
    conv_lhs => rw [← B.sum_repr x.1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
    have hne : prodBDeg D₁ D₂ t ≠ k :=
      fun heq ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩)
    rw [prodBlock_repr_eq_zero_of_ne D₁ D₂ x.2 t hne, zero_smul]
  have hy_sum : y.1 = ∑ s ∈ Sy, B.repr y.1 s • B s := by
    conv_lhs => rw [← B.sum_repr y.1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    have hne : prodBDeg D₁ D₂ s ≠ (S₁.prod S₂).dim - k :=
      fun heq ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, heq⟩)
    rw [prodBlock_repr_eq_zero_of_ne D₁ D₂ y.2 s hne, zero_smul]
  let term : { t // t ∈ Sx } → { s // s ∈ Sy } → (S₁.prod S₂).piece (S₁.prod S₂).dim := fun t s ↦
    have ht : prodBDeg D₁ D₂ t.1 = k := (Finset.mem_filter.mp t.2).2
    have hs : prodBDeg D₁ D₂ s.1 = (S₁.prod S₂).dim - k := (Finset.mem_filter.mp s.2).2
    have hts : prodBDeg D₁ D₂ t.1 + prodBDeg D₁ D₂ s.1 = (S₁.prod S₂).dim := by omega
    ⟨(B.repr x.1 t.1 * B.repr y.1 s.1) • (B t.1 * B s.1),
      ((S₁.prod S₂).piece _).smul_mem _
        (hts ▸ SetLike.GradedMul.mul_mem
          (prodStrBasis_mem D₁ D₂ t.1) (prodStrBasis_mem D₁ D₂ s.1))⟩
  have hxy_sub : (⟨x.1 * y.1, mul_mem_top_of_le (S₁.prod S₂).piece _ hk x.2 y.2⟩ :
        (S₁.prod S₂).piece (S₁.prod S₂).dim) =
      ∑ t ∈ Sx.attach, ∑ s ∈ Sy.attach, term t s := by
    apply Subtype.ext
    rw [Submodule.coe_sum]; simp_rw [Submodule.coe_sum]
    change x.1 * y.1 =
      ∑ t ∈ Sx.attach, ∑ s ∈ Sy.attach, (B.repr x.1 t.1 * B.repr y.1 s.1) • (B t.1 * B s.1)
    calc x.1 * y.1
        = (∑ t ∈ Sx, B.repr x.1 t • B t) * (∑ s ∈ Sy, B.repr y.1 s • B s) := by
            rw [← hx_sum, ← hy_sum]
      _ = ∑ t ∈ Sx, ∑ s ∈ Sy, (B.repr x.1 t * B.repr y.1 s) • (B t * B s) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_mul_smul_comm]
      _ = _ := by
            rw [← Finset.sum_attach Sx]
            refine Finset.sum_congr rfl fun t _ ↦
              (Finset.sum_attach Sy
                (fun s ↦ (B.repr x.1 t.1 * B.repr y.1 s) • (B t.1 * B s))).symm
  rw [hxy_sub, map_sum]; simp_rw [map_sum]
  let pairVal : (ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) →
      (ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂) → ℝ := fun t s ↦
    (B.repr x.1 t * B.repr y.1 s) *
      if t.1.1 = s.1.1 ∧ t.2.1 = s.2.1 ∧
          t.1.2.1 + s.1.2.1 = S₁.dim - 2 * D₁.primDeg t.1.1 ∧
          t.2.2.1 + s.2.2.1 = S₂.dim - 2 * D₂.primDeg t.2.1 then
        (-1 : ℝ) ^ prodShift D₁ D₂ (t.1.1, t.2.1) * prodW D₁ D₂ (t.1.1, t.2.1)
      else 0
  have hterm_val : ∀ (t : { t // t ∈ Sx }) (s : { s // s ∈ Sy }),
      (S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂) (term t s) = pairVal t.1 s.1 := fun t s ↦ by
    have ht : prodBDeg D₁ D₂ t.1 = k := (Finset.mem_filter.mp t.2).2
    have hs : prodBDeg D₁ D₂ s.1 = (S₁.prod S₂).dim - k := (Finset.mem_filter.mp s.2).2
    have hts : prodBDeg D₁ D₂ t.1 + prodBDeg D₁ D₂ s.1 = (S₁.prod S₂).dim := by omega
    have hsm : term t s = (B.repr x.1 t.1 * B.repr y.1 s.1) •
        ⟨B t.1 * B s.1, hts ▸ SetLike.GradedMul.mul_mem
          (prodStrBasis_mem D₁ D₂ t.1) (prodStrBasis_mem D₁ D₂ s.1)⟩ := rfl
    rw [hsm, map_smul, smul_eq_mul, prodBlock_deg_basis_mul D₁ D₂ t.1 s.1 hts]
  simp_rw [hterm_val]
  have hattach_eq :
      ∑ t ∈ Sx.attach, ∑ s ∈ Sy.attach, pairVal t.1 s.1 =
      ∑ t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂,
        ∑ s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂, pairVal t s := by
    have h1 : ∀ t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂,
        ∑ s ∈ Sy.attach, pairVal t s.1 =
          ∑ s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂, pairVal t s := fun t ↦ by
      rw [Finset.sum_attach Sy (fun s ↦ pairVal t s)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
      have hne : prodBDeg D₁ D₂ s ≠ (S₁.prod S₂).dim - k :=
        fun heq ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, heq⟩)
      dsimp only [pairVal]
      rw [prodBlock_repr_eq_zero_of_ne D₁ D₂ y.2 s hne, mul_zero, zero_mul]
    simp_rw [h1]
    rw [Finset.sum_attach Sx (fun t ↦ ∑ s, pairVal t s)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
    have hne : prodBDeg D₁ D₂ t ≠ k :=
      fun heq ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩)
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    dsimp only [pairVal]
    rw [prodBlock_repr_eq_zero_of_ne D₁ D₂ x.2 t hne, zero_mul, zero_mul]
  rw [hattach_eq]
  have hinner : ∀ t : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂,
      ∑ s : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂, pairVal t s =
      (-1 : ℝ) ^ prodShift D₁ D₂ (t.1.1, t.2.1) * prodW D₁ D₂ (t.1.1, t.2.1) *
        (B.repr x.1 t * B.repr y.1
          (⟨t.1.1, ⟨S₁.dim - 2 * D₁.primDeg t.1.1 - t.1.2.1, by omega⟩⟩,
            ⟨t.2.1, ⟨S₂.dim - 2 * D₂.primDeg t.2.1 - t.2.2.1, by omega⟩⟩)) :=
    fun ⟨⟨s₁, r₁⟩, ⟨s₂, r₂⟩⟩ ↦ by
      let s₀ : ProdStrIdx₁ D₁ × ProdStrIdx₂ D₂ :=
        (⟨s₁, ⟨S₁.dim - 2 * D₁.primDeg s₁ - r₁.1, by omega⟩⟩,
          ⟨s₂, ⟨S₂.dim - 2 * D₂.primDeg s₂ - r₂.1, by omega⟩⟩)
      rw [Finset.sum_eq_single s₀]
      · have hr1_le : r₁.1 ≤ S₁.dim - 2 * D₁.primDeg s₁ := Nat.lt_succ_iff.mp r₁.2
        have hr2_le : r₂.1 ≤ S₂.dim - 2 * D₂.primDeg s₂ := Nat.lt_succ_iff.mp r₂.2
        have hcond : s₁ = s₀.1.1 ∧ s₂ = s₀.2.1 ∧
            r₁.1 + s₀.1.2.1 = S₁.dim - 2 * D₁.primDeg s₁ ∧
            r₂.1 + s₀.2.2.1 = S₂.dim - 2 * D₂.primDeg s₂ :=
          ⟨rfl, rfl, by dsimp [s₀]; omega, by dsimp [s₀]; omega⟩
        dsimp only [pairVal]
        simp only [hcond, and_self, ↓reduceIte]
        ring
      · intro s _ hne
        have hcond : ¬ (s₁ = s.1.1 ∧ s₂ = s.2.1 ∧
            r₁.1 + s.1.2.1 = S₁.dim - 2 * D₁.primDeg s₁ ∧
            r₂.1 + s.2.2.1 = S₂.dim - 2 * D₂.primDeg s₂) := by
          rintro ⟨he1, he2, hr1, hr2⟩
          apply hne
          rcases s with ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
          dsimp only at he1 he2 hr1 hr2
          subst he1; subst he2
          exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [s₀]; omega))))
            (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [s₀]; omega))))
        dsimp only [pairVal]
        simp only [hcond, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [bivarPair_def, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ rfl

include D₁ D₂ in
private lemma prod_poincare :
    SatisfiesPoincareDuality (S₁.prod S₂).piece (S₁.prod S₂).dim
      ((S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂)) := by
  intro k hk
  constructor
  · intro x₁ x₂ hEq
    have hdiff : x₁ - x₂ = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Submodule.coe_zero]
      refine prodBlock_eq_zero_of_proj D₁ D₂ fun σ ↦ ?_
      ext p
      by_cases hdeg : prodShift D₁ D₂ σ + p.1.1 + p.2.1 = k
      · let p' : Fin (prodA D₁ D₂ σ + 1) × Fin (prodB D₁ D₂ σ + 1) :=
          (⟨prodA D₁ D₂ σ - p.1.1, by omega⟩, ⟨prodB D₁ D₂ σ - p.2.1, by omega⟩)
        have hp'_deg : p'.1.1 + p'.2.1 = (S₁.prod S₂).dim - k - prodShift D₁ D₂ σ := by
          have := prodAB_shift D₁ D₂ σ
          have h1 := Nat.lt_succ_iff.mp p.1.2
          have h2 := Nat.lt_succ_iff.mp p.2.2
          dsimp only [p']; omega
        let u : BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) := fun q ↦ if q = p' then 1 else 0
        have hu_mem : u ∈ bivarPiece _ _ ((S₁.prod S₂).dim - k - prodShift D₁ D₂ σ) :=
          fun q hq ↦ by
            have hne : q ≠ p' := fun heq ↦ hq (heq ▸ hp'_deg)
            simp [u, hne]
        have hy_mem : prodBlockInj D₁ D₂ σ u ∈ (S₁.prod S₂).piece ((S₁.prod S₂).dim - k) := by
          have hm := prodBlock_inj_mem_piece D₁ D₂ σ hu_mem
          have hsum_dk : prodShift D₁ D₂ σ + ((S₁.prod S₂).dim - k - prodShift D₁ D₂ σ) =
              (S₁.prod S₂).dim - k := by
            have := prodAB_shift D₁ D₂ σ
            have h1 := Nat.lt_succ_iff.mp p.1.2
            have h2 := Nat.lt_succ_iff.mp p.2.2
            omega
          rwa [hsum_dk] at hm
        let y : (S₁.prod S₂).piece ((S₁.prod S₂).dim - k) := ⟨_, hy_mem⟩
        have h0 : poincarePairing (S₁.prod S₂).piece (S₁.prod S₂).dim
            ((S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂)) k hk (x₁ - x₂) y = 0 := by
          rw [map_sub, LinearMap.sub_apply, hEq, sub_self]
        rw [poincarePairing_apply, prodBlock_pair D₁ D₂ hk (x₁ - x₂) y] at h0
        have hsum_single : ∑ τ : D₁.PrimIdx × D₂.PrimIdx,
            (-1 : ℝ) ^ prodShift D₁ D₂ τ * prodW D₁ D₂ τ *
              bivarPair _ _ (prodBlockProj D₁ D₂ τ (x₁ - x₂).1) (prodBlockProj D₁ D₂ τ y.1) =
            (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
              prodBlockProj D₁ D₂ σ (x₁ - x₂).1 p := by
          rw [Finset.sum_eq_single σ]
          · congr 1
            change bivarPair _ _ _ (prodBlockProj D₁ D₂ σ (prodBlockInj D₁ D₂ σ u)) = _
            rw [prodBlock_proj_inj]
            simp only [↓reduceDIte, bivarPair_def]
            rw [Finset.sum_eq_single p]
            · simp [u, p']
            · intro q _ hqp
              have hne : (⟨prodA D₁ D₂ σ - q.1.1, by omega⟩,
                  ⟨prodB D₁ D₂ σ - q.2.1, by omega⟩) ≠ p' := by
                intro heq; apply hqp
                have h1 := Nat.lt_succ_iff.mp q.1.2; have h2 := Nat.lt_succ_iff.mp q.2.2
                have h3 := Nat.lt_succ_iff.mp p.1.2; have h4 := Nat.lt_succ_iff.mp p.2.2
                have hp1 := congrArg (fun z : Fin _ × Fin _ ↦ z.1.1) heq
                have hp2 := congrArg (fun z : Fin _ × Fin _ ↦ z.2.1) heq
                dsimp only [p'] at hp1 hp2
                exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
              simp [u, hne]
            · intro hnot; exact absurd (Finset.mem_univ p) hnot
          · intro τ _ hne
            change (-1 : ℝ) ^ _ * _ * bivarPair _ _ _
              (prodBlockProj D₁ D₂ τ (prodBlockInj D₁ D₂ σ u)) = 0
            rw [prodBlock_proj_inj]
            simp only [hne, ↓reduceDIte, bivarPair_zero_right, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ σ) hnot
        rw [hsum_single] at h0
        have hcoeff_ne : (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num))
            (ne_of_gt (mul_pos (D₁.primWeight_pos σ.1) (D₂.primWeight_pos σ.2)))
        exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
      · exact prodBlock_repr_eq_zero_of_ne D₁ D₂ (x₁ - x₂).2 (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
          (by dsimp only [prodShift, prodBDeg] at hdeg ⊢; omega)
    exact sub_eq_zero.mp hdiff
  · intro φ
    let u : (σ : D₁.PrimIdx × D₂.PrimIdx) → BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) :=
      fun σ p ↦
        if hdeg : prodShift D₁ D₂ σ + p.1.1 + p.2.1 = k then
          let p' : Fin (prodA D₁ D₂ σ + 1) × Fin (prodB D₁ D₂ σ + 1) :=
            (⟨prodA D₁ D₂ σ - p.1.1, by omega⟩, ⟨prodB D₁ D₂ σ - p.2.1, by omega⟩)
          have hmem' : prodStrBasis D₁ D₂ (⟨σ.1, p'.1⟩, ⟨σ.2, p'.2⟩) ∈
              (S₁.prod S₂).piece ((S₁.prod S₂).dim - k) := by
            have hdeg' : prodBDeg D₁ D₂ (⟨σ.1, p'.1⟩, ⟨σ.2, p'.2⟩) = (S₁.prod S₂).dim - k := by
              have := prodAB_shift D₁ D₂ σ
              have h1 := Nat.lt_succ_iff.mp p.1.2; have h2 := Nat.lt_succ_iff.mp p.2.2
              dsimp only [p', prodBDeg, prodShift] at *; omega
            exact hdeg' ▸ prodStrBasis_mem D₁ D₂ (⟨σ.1, p'.1⟩, ⟨σ.2, p'.2⟩)
          ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ)⁻¹ *
            φ ⟨prodStrBasis D₁ D₂ (⟨σ.1, p'.1⟩, ⟨σ.2, p'.2⟩), hmem'⟩
        else 0
    have hx_mem : (∑ σ : D₁.PrimIdx × D₂.PrimIdx, prodBlockInj D₁ D₂ σ (u σ)) ∈
        (S₁.prod S₂).piece k := by
      refine Submodule.sum_mem _ fun σ _ ↦ ?_
      by_cases hle : prodShift D₁ D₂ σ ≤ k
      · have hu_mem : u σ ∈ bivarPiece _ _ (k - prodShift D₁ D₂ σ) := fun p hp ↦ by
          have hne : ¬ (prodShift D₁ D₂ σ + p.1.1 + p.2.1 = k) := by omega
          simp only [u, hne, ↓reduceDIte]
        have hm := prodBlock_inj_mem_piece D₁ D₂ σ hu_mem
        rwa [Nat.add_sub_cancel' hle] at hm
      · have hu0 : u σ = 0 := by
          ext p
          have hne : ¬ (prodShift D₁ D₂ σ + p.1.1 + p.2.1 = k) := by omega
          simp only [u, hne, ↓reduceDIte, Pi.zero_apply]
        rw [hu0, map_zero]; exact Submodule.zero_mem _
    let x : (S₁.prod S₂).piece k := ⟨∑ σ, prodBlockInj D₁ D₂ σ (u σ), hx_mem⟩
    refine ⟨x, LinearMap.ext fun y ↦ ?_⟩
    rw [poincarePairing_apply, prodBlock_pair D₁ D₂ hk x y]
    have hproj_x : ∀ σ, prodBlockProj D₁ D₂ σ x.1 = u σ := fun σ ↦ by
      change prodBlockProj D₁ D₂ σ (∑ τ, prodBlockInj D₁ D₂ τ (u τ)) = u σ
      rw [map_sum, Finset.sum_eq_single σ]
      · rw [prodBlock_proj_inj]; simp only [↓reduceDIte]
      · intro τ _ hne; rw [prodBlock_proj_inj]; simp only [hne.symm, ↓reduceDIte]
      · intro hnot; exact absurd (Finset.mem_univ σ) hnot
    simp_rw [hproj_x]
    have hy_expand : y = ∑ σ : D₁.PrimIdx × D₂.PrimIdx,
        ∑ q : Fin (prodA D₁ D₂ σ + 1) × Fin (prodB D₁ D₂ σ + 1),
          if hq : prodShift D₁ D₂ σ + q.1.1 + q.2.1 = (S₁.prod S₂).dim - k then
            prodBlockProj D₁ D₂ σ y.1 q •
              ⟨prodStrBasis D₁ D₂ (⟨σ.1, q.1⟩, ⟨σ.2, q.2⟩),
                (by dsimp only [prodShift, prodBDeg] at hq ⊢; omega :
                  prodBDeg D₁ D₂ (⟨σ.1, q.1⟩, ⟨σ.2, q.2⟩) =
                  (S₁.prod S₂).dim - k) ▸ prodStrBasis_mem D₁ D₂ _⟩
          else 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]; simp_rw [Submodule.coe_sum]
      conv_lhs => rw [prodBlock_sum D₁ D₂ y.1]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : prodShift D₁ D₂ σ + q.1.1 + q.2.1 = (S₁.prod S₂).dim - k
      · simp only [hq, ↓reduceDIte]; rfl
      · simp only [hq, ↓reduceDIte, Submodule.coe_zero]
        have h0 : prodBlockProj D₁ D₂ σ y.1 q = 0 :=
          prodBlock_repr_eq_zero_of_ne D₁ D₂ y.2 (⟨σ.1, q.1⟩, ⟨σ.2, q.2⟩)
            (by dsimp only [prodShift, prodBDeg] at hq ⊢; omega)
        rw [h0, zero_smul]
    conv_rhs => rw [hy_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [bivarPair_def, Finset.mul_sum, map_sum]
    refine Fintype.sum_equiv
      (Equiv.prodCongr
        ⟨fun i : Fin (prodA D₁ D₂ σ + 1) ↦ ⟨prodA D₁ D₂ σ - i.1, by omega⟩,
         fun i : Fin (prodA D₁ D₂ σ + 1) ↦ ⟨prodA D₁ D₂ σ - i.1, by omega⟩,
         fun i ↦ Fin.ext (by have := Nat.lt_succ_iff.mp i.2; dsimp only; omega),
         fun i ↦ Fin.ext (by have := Nat.lt_succ_iff.mp i.2; dsimp only; omega)⟩
        ⟨fun j : Fin (prodB D₁ D₂ σ + 1) ↦ ⟨prodB D₁ D₂ σ - j.1, by omega⟩,
         fun j : Fin (prodB D₁ D₂ σ + 1) ↦ ⟨prodB D₁ D₂ σ - j.1, by omega⟩,
         fun j ↦ Fin.ext (by have := Nat.lt_succ_iff.mp j.2; dsimp only; omega),
         fun j ↦ Fin.ext (by have := Nat.lt_succ_iff.mp j.2; dsimp only; omega)⟩)
      _ _ fun ⟨p₁, p₂⟩ ↦ ?_
    have h1 := Nat.lt_succ_iff.mp p₁.2
    have h2 := Nat.lt_succ_iff.mp p₂.2
    have hsh := prodAB_shift D₁ D₂ σ
    simp only [Equiv.prodCongr_apply, Equiv.coe_fn_mk, Prod.map_apply]
    by_cases hdeg : prodShift D₁ D₂ σ + p₁.1 + p₂.1 = k
    · have hdeg' : prodShift D₁ D₂ σ + (prodA D₁ D₂ σ - p₁.1) +
          (prodB D₁ D₂ σ - p₂.1) = (S₁.prod S₂).dim - k := by omega
      simp only [u, hdeg, hdeg', ↓reduceDIte, map_smul, smul_eq_mul]
      have hcoeff_ne : (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num))
          (ne_of_gt (mul_pos (D₁.primWeight_pos σ.1) (D₂.primWeight_pos σ.2)))
      have hcancel : (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
          ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ)⁻¹ = 1 := mul_inv_cancel₀ hcoeff_ne
      calc (-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
            (((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ)⁻¹ *
              φ ⟨prodStrBasis D₁ D₂
                  (⟨σ.1, ⟨prodA D₁ D₂ σ - p₁.1, _⟩⟩,
                   ⟨σ.2, ⟨prodB D₁ D₂ σ - p₂.1, _⟩⟩), _⟩ *
              prodBlockProj D₁ D₂ σ y.1
                (⟨prodA D₁ D₂ σ - p₁.1, _⟩, ⟨prodB D₁ D₂ σ - p₂.1, _⟩))
          = ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
              ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ)⁻¹) *
            (prodBlockProj D₁ D₂ σ y.1
                (⟨prodA D₁ D₂ σ - p₁.1, _⟩, ⟨prodB D₁ D₂ σ - p₂.1, _⟩) *
              φ ⟨prodStrBasis D₁ D₂
                  (⟨σ.1, ⟨prodA D₁ D₂ σ - p₁.1, _⟩⟩,
                   ⟨σ.2, ⟨prodB D₁ D₂ σ - p₂.1, _⟩⟩), _⟩) := by ring
        _ = _ := by rw [hcancel, one_mul]
    · have hdeg' : ¬ (prodShift D₁ D₂ σ + (prodA D₁ D₂ σ - p₁.1) +
          (prodB D₁ D₂ σ - p₂.1) = (S₁.prod S₂).dim - k) := by omega
      simp only [u, hdeg, hdeg', ↓reduceDIte, zero_mul, mul_zero, map_zero]

include D₁ D₂ in
private lemma prod_hardLefschetz :
    SatisfiesHardLefschetz (S₁.prod S₂).piece (S₁.prod S₂).dim
      (SimplicialFan.prodClass h₁ h₂).2 := by
  intro k hk
  constructor
  · intro x₁ x₂ hEq
    have hdiff : x₁ - x₂ = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Submodule.coe_zero]
      refine prodBlock_eq_zero_of_proj D₁ D₂ fun σ ↦ ?_
      have hL0 : (SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) *
          (x₁ - x₂).1 = 0 := by
        have h1 : lefschetzMap (S₁.prod S₂).piece (S₁.prod S₂).dim
            (SimplicialFan.prodClass h₁ h₂).2 k hk (x₁ - x₂) = 0 := by
          rw [map_sub, hEq, sub_self]
        have h2 := congrArg Subtype.val h1
        rw [coe_lefschetzMap_apply, Submodule.coe_zero] at h2
        exact h2
      by_cases hle : prodShift D₁ D₂ σ ≤ k
      · have hsh := prodAB_shift D₁ D₂ σ
        have hbi := @bivarL_pow_bijective
          (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) (k - prodShift D₁ D₂ σ) (by omega)
        have hexp : prodA D₁ D₂ σ + prodB D₁ D₂ σ - 2 * (k - prodShift D₁ D₂ σ) =
            (S₁.prod S₂).dim - 2 * k := by omega
        have hmem := (prodBlock_proj_mem_piece D₁ D₂ (x₁ - x₂).2 σ).2 hle
        have hmap0 : (bivarL _ _ ^ (prodA D₁ D₂ σ + prodB D₁ D₂ σ -
            2 * (k - prodShift D₁ D₂ σ))) (prodBlockProj D₁ D₂ σ (x₁ - x₂).1) = 0 := by
          rw [hexp, ← prodBlock_proj_L_pow, hL0, map_zero]
        have heq_sub : (⟨prodBlockProj D₁ D₂ σ (x₁ - x₂).1, hmem⟩ :
            bivarPiece _ _ (k - prodShift D₁ D₂ σ)) = 0 :=
          hbi.1 (Subtype.ext (by dsimp only; rw [hmap0, Submodule.coe_zero, map_zero]))
        exact congrArg Subtype.val heq_sub
      · exact (prodBlock_proj_mem_piece D₁ D₂ (x₁ - x₂).2 σ).1 (by omega)
    exact sub_eq_zero.mp hdiff
  · intro y
    have hex : ∀ σ : D₁.PrimIdx × D₂.PrimIdx,
        ∃ u : BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ),
          (prodShift D₁ D₂ σ ≤ k → u ∈ bivarPiece _ _ (k - prodShift D₁ D₂ σ)) ∧
          (k < prodShift D₁ D₂ σ → u = 0) ∧
          (bivarL _ _ ^ ((S₁.prod S₂).dim - 2 * k)) u = prodBlockProj D₁ D₂ σ y.1 := fun σ ↦ by
      have hsh := prodAB_shift D₁ D₂ σ
      by_cases hle : prodShift D₁ D₂ σ ≤ k
      · have hbi := @bivarL_pow_bijective
          (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) (k - prodShift D₁ D₂ σ) (by omega)
        have hexp : prodA D₁ D₂ σ + prodB D₁ D₂ σ - 2 * (k - prodShift D₁ D₂ σ) =
            (S₁.prod S₂).dim - 2 * k := by omega
        have hdeg_y : prodA D₁ D₂ σ + prodB D₁ D₂ σ - (k - prodShift D₁ D₂ σ) =
            ((S₁.prod S₂).dim - k) - prodShift D₁ D₂ σ := by omega
        have hy_mem : prodBlockProj D₁ D₂ σ y.1 ∈
            bivarPiece _ _ (prodA D₁ D₂ σ + prodB D₁ D₂ σ - (k - prodShift D₁ D₂ σ)) := by
          rw [hdeg_y]
          exact (prodBlock_proj_mem_piece D₁ D₂ y.2 σ).2 (by omega)
        obtain ⟨u, hu⟩ := hbi.2 ⟨prodBlockProj D₁ D₂ σ y.1, hy_mem⟩
        exact ⟨u.1, fun _ ↦ u.2, fun hlt ↦ absurd hlt (not_lt.mpr hle),
          by rw [← hexp]; exact congrArg Subtype.val hu⟩
      · refine ⟨0, fun h ↦ absurd h hle, fun _ ↦ rfl, ?_⟩
        rw [map_zero]; symm; ext p
        have h1 := Nat.lt_succ_iff.mp p.1.2; have h2 := Nat.lt_succ_iff.mp p.2.2
        exact prodBlock_repr_eq_zero_of_ne D₁ D₂ y.2 (⟨σ.1, p.1⟩, ⟨σ.2, p.2⟩)
          (by dsimp only [prodShift, prodBDeg] at hsh hle ⊢; omega)
    let u : (σ : D₁.PrimIdx × D₂.PrimIdx) → BivarSpace (prodA D₁ D₂ σ) (prodB D₁ D₂ σ) :=
      fun σ ↦ (hex σ).choose
    have hu_spec := fun σ ↦ (hex σ).choose_spec
    have hx_mem : (∑ σ : D₁.PrimIdx × D₂.PrimIdx, prodBlockInj D₁ D₂ σ (u σ)) ∈
        (S₁.prod S₂).piece k := by
      refine Submodule.sum_mem _ fun σ _ ↦ ?_
      by_cases hle : prodShift D₁ D₂ σ ≤ k
      · have hm := prodBlock_inj_mem_piece D₁ D₂ σ ((hu_spec σ).1 hle)
        rwa [Nat.add_sub_cancel' hle] at hm
      · have hu0 : u σ = 0 := (hu_spec σ).2.1 (by omega)
        rw [hu0, map_zero]; exact Submodule.zero_mem _
    refine ⟨⟨∑ σ, prodBlockInj D₁ D₂ σ (u σ), hx_mem⟩, Subtype.ext ?_⟩
    rw [coe_lefschetzMap_apply]
    apply sub_eq_zero.mp
    refine prodBlock_eq_zero_of_proj D₁ D₂ fun σ ↦ ?_
    rw [map_sub, prodBlock_proj_L_pow]
    have hproj_sum : prodBlockProj D₁ D₂ σ (∑ τ, prodBlockInj D₁ D₂ τ (u τ)) = u σ := by
      rw [map_sum, Finset.sum_eq_single σ]
      · rw [prodBlock_proj_inj]; simp only [↓reduceDIte]
      · intro τ _ hne; rw [prodBlock_proj_inj]; simp only [hne.symm, ↓reduceDIte]
      · intro hnot; exact absurd (Finset.mem_univ σ) hnot
    rw [hproj_sum, (hu_spec σ).2.2, sub_self]

include D₁ D₂ in
private lemma prod_hodgeRiemann :
    SatisfiesHodgeRiemann (S₁.prod S₂).piece (S₁.prod S₂).dim
      ((S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂)) (SimplicialFan.prodClass h₁ h₂).2 := by
  intro k hk x hx hx_ne
  rw [lefschetzBilin_apply]
  have hmul_eq : (⟨(SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) * (x.1 * x.1),
        pow_sub_two_mul_mul_mem_top (S₁.prod S₂).piece (S₁.prod S₂).dim
          (SimplicialFan.prodClass h₁ h₂).2 hk x.2 x.2⟩ :
        (S₁.prod S₂).piece (S₁.prod S₂).dim) =
      ⟨x.1 * ((SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) * x.1),
        mul_mem_top_of_le (S₁.prod S₂).piece (S₁.prod S₂).dim (by omega) x.2
          (pow_sub_two_mul_mem (S₁.prod S₂).piece (S₁.prod S₂).dim
            (SimplicialFan.prodClass h₁ h₂).2 hk x.2)⟩ := by
    apply Subtype.ext; ring
  rw [hmul_eq, prodBlock_pair D₁ D₂ (by omega) x
      ⟨(SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) * x.1,
        pow_sub_two_mul_mem (S₁.prod S₂).piece (S₁.prod S₂).dim
          (SimplicialFan.prodClass h₁ h₂).2 hk x.2⟩,
    Finset.mul_sum]
  have hprim_L : (SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k + 1) * x.1 = 0 :=
    (mem_kahlerPrimitive_iff (S₁.prod S₂).piece (S₁.prod S₂).dim).mp hx
  have hex_ne : ∃ σ : D₁.PrimIdx × D₂.PrimIdx, prodBlockProj D₁ D₂ σ x.1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx_ne (Subtype.ext (prodBlock_eq_zero_of_proj D₁ D₂ hall))
  obtain ⟨σ₀, hσ₀⟩ := hex_ne
  have hterm_pos : ∀ σ : D₁.PrimIdx × D₂.PrimIdx, prodBlockProj D₁ D₂ σ x.1 ≠ 0 →
      0 < (-1 : ℝ) ^ k * ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
        bivarPair _ _ (prodBlockProj D₁ D₂ σ x.1)
          (prodBlockProj D₁ D₂ σ
            ((SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) * x.1))) := by
    intro σ hne
    have hle : prodShift D₁ D₂ σ ≤ k := by
      by_contra hlt
      exact hne ((prodBlock_proj_mem_piece D₁ D₂ x.2 σ).1 (by omega))
    have hsh := prodAB_shift D₁ D₂ σ
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ prodShift D₁ D₂ σ =
        (-1 : ℝ) ^ (k - prodShift D₁ D₂ σ) := by
      have hsq : (-1 : ℝ) ^ prodShift D₁ D₂ σ * (-1 : ℝ) ^ prodShift D₁ D₂ σ = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ k * (-1 : ℝ) ^ prodShift D₁ D₂ σ
          = (-1 : ℝ) ^ ((k - prodShift D₁ D₂ σ) + prodShift D₁ D₂ σ) *
              (-1 : ℝ) ^ prodShift D₁ D₂ σ := by rw [Nat.sub_add_cancel hle]
        _ = (-1 : ℝ) ^ (k - prodShift D₁ D₂ σ) *
            ((-1 : ℝ) ^ prodShift D₁ D₂ σ * (-1 : ℝ) ^ prodShift D₁ D₂ σ) := by rw [pow_add]; ring
        _ = _ := by rw [hsq, mul_one]
    have hexp : (S₁.prod S₂).dim - 2 * k =
        prodA D₁ D₂ σ + prodB D₁ D₂ σ - 2 * (k - prodShift D₁ D₂ σ) := by omega
    have hrearr : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ *
          bivarPair _ _ (prodBlockProj D₁ D₂ σ x.1)
            (prodBlockProj D₁ D₂ σ
              ((SimplicialFan.prodClass h₁ h₂).1 ^ ((S₁.prod S₂).dim - 2 * k) * x.1))) =
        prodW D₁ D₂ σ *
          ((-1 : ℝ) ^ (k - prodShift D₁ D₂ σ) *
            bivarPair _ _ (prodBlockProj D₁ D₂ σ x.1)
              ((bivarL _ _ ^ (prodA D₁ D₂ σ + prodB D₁ D₂ σ - 2 * (k - prodShift D₁ D₂ σ)))
                (prodBlockProj D₁ D₂ σ x.1))) := by
      rw [prodBlock_proj_L_pow, hexp]
      calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ prodShift D₁ D₂ σ * prodW D₁ D₂ σ * bivarPair _ _ _ _)
          = prodW D₁ D₂ σ *
            (((-1 : ℝ) ^ k * (-1 : ℝ) ^ prodShift D₁ D₂ σ) * bivarPair _ _ _ _) := by ring
        _ = _ := by rw [hsign]
    rw [hrearr]
    have hprim_σ : (bivarL _ _ ^ (prodA D₁ D₂ σ + prodB D₁ D₂ σ -
        2 * (k - prodShift D₁ D₂ σ) + 1)) (prodBlockProj D₁ D₂ σ x.1) = 0 := by
      have hexp1 : prodA D₁ D₂ σ + prodB D₁ D₂ σ - 2 * (k - prodShift D₁ D₂ σ) + 1 =
          (S₁.prod S₂).dim - 2 * k + 1 := by omega
      rw [hexp1, ← prodBlock_proj_L_pow, hprim_L, map_zero]
    exact mul_pos (mul_pos (D₁.primWeight_pos σ.1) (D₂.primWeight_pos σ.2))
      (bivarHR (by omega) ((prodBlock_proj_mem_piece D₁ D₂ x.2 σ).2 hle) hprim_σ hne)
  refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨σ₀, Finset.mem_univ σ₀, hterm_pos σ₀ hσ₀⟩
  by_cases hne : prodBlockProj D₁ D₂ σ x.1 = 0
  · rw [hne, bivarPair_zero_left, mul_zero, mul_zero]
  · exact le_of_lt (hterm_pos σ hne)

end ProdKunnethHelpers

@[expose] public section

/-- **Kähler Künneth Theorem**: if two balanced simplicial fans satisfy the Kähler package at
degree-`1` classes `h₁` and `h₂`, then their Cartesian product `S₁.prod S₂` satisfies the Kähler
package at `prodClass h₁ h₂`. -/
theorem satisfiesKahlerPackage_prod {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (hbal₁ : S₁.IsBalanced) (hbal₂ : S₂.IsBalanced)
    {h₁ : S₁.piece 1} {h₂ : S₂.piece 1}
    (hKP₁ : SatisfiesKahlerPackage S₁.piece S₁.dim (S₁.balancedDeg hbal₁) h₁.2)
    (hKP₂ : SatisfiesKahlerPackage S₂.piece S₂.dim (S₂.balancedDeg hbal₂) h₂.2) :
    SatisfiesKahlerPackage (S₁.prod S₂).piece (S₁.prod S₂).dim
      ((S₁.prod S₂).balancedDeg (hbal₁.prod hbal₂))
      (SimplicialFan.prodClass h₁ h₂).2 := by
  let _ : GradedAlgebra S₁.piece := S₁.gradedAlgebraPiece
  let _ : GradedAlgebra S₂.piece := S₂.gradedAlgebraPiece
  let _ : GradedAlgebra (S₁.prod S₂).piece := (S₁.prod S₂).gradedAlgebraPiece
  obtain ⟨D₁⟩ := exists_primitiveStringData S₁.piece S₁.dim (S₁.balancedDeg hbal₁) h₁.2
    (fun k hk ↦ S₁.piece_eq_bot_of_gt hk) hKP₁
  obtain ⟨D₂⟩ := exists_primitiveStringData S₂.piece S₂.dim (S₂.balancedDeg hbal₂) h₂.2
    (fun k hk ↦ S₂.piece_eq_bot_of_gt hk) hKP₂
  exact ⟨prod_poincare D₁ D₂, prod_hardLefschetz D₁ D₂, prod_hodgeRiemann D₁ D₂⟩

end

end KahlerKunneth

end GradedAlgebra



