/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.CompactCube

/-!
# Existential Normal Form and Open-Cube Parametrization

Establishes the exact equivalence between first-order existential definability in
`Real.restrictedQuasianalyticFamily C` and finite open-cube quasianalytic parametrizations
(`Real.IsQAParametrizable C`):

1. **Closure properties of `IsCompactProj`**: finite unions, finite intersections, coordinate
   preimages, and projections along compact unit-cube fibers.
2. **Compactified term graphs**: every `IsTermFun (restrictedQuasianalyticFamily C)` has an
   `IsCompactProj C` compactified graph, hence every `IsQFDefinableIn` set and its complement
   have `IsCompactProj C` compactifications.
3. **Existential normal form**: `IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S`
   holds iff `compactifyPi '' S` is `IsQAParametrizable C`.

## Main declarations

* `Real.IsQuasianalyticClass.isExistentialDefinableIn_iff_isQAParametrizable`,
  `Real.IsQuasianalyticClass.isExistentialDefinableIn_iff_isQAParametrizable_of_subset`:
  equivalence between existential definability and finite open-cube parametrization.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 4. Closure properties of `IsCompactProj` and compactified term graphs -/

private def leftBlock (n m₁ m₂ : ℕ) : Fin (n + m₁) → Fin (n + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd n (Fin.castAdd m₂ j))

private def rightBlock (n m₁ m₂ : ℕ) : Fin (n + m₂) → Fin (n + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd n (Fin.natAdd m₁ j))

private lemma append_comp_leftBlock {n m₁ m₂ : ℕ} (u : Fin n → ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    Fin.append u (Fin.append v₁ v₂) ∘ leftBlock n m₁ m₂ = Fin.append u v₁ := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [leftBlock]

private lemma append_comp_rightBlock {n m₁ m₂ : ℕ} (u : Fin n → ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    Fin.append u (Fin.append v₁ v₂) ∘ rightBlock n m₁ m₂ = Fin.append u v₂ := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [rightBlock]

private lemma append_mem_unitCube_iff {n m : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ} :
    Fin.append u v ∈ Real.unitCube (n + m) ↔ u ∈ Real.unitCube n ∧ v ∈ Real.unitCube m := by
  simp only [Real.mem_unitCube_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd m i),
      fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd n j)⟩
  · rintro ⟨hu, hv⟩ i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [Fin.append_left] using hu a
    · simpa [Fin.append_right] using hv b

private lemma exists_mem_unitCube_split {m₁ m₂ : ℕ} (P : (Fin (m₁ + m₂) → ℝ) → Prop) :
    (∃ v ∈ Real.unitCube (m₁ + m₂), P v) ↔
      ∃ v₁ ∈ Real.unitCube m₁, ∃ v₂ ∈ Real.unitCube m₂, P (Fin.append v₁ v₂) := by
  constructor
  · rintro ⟨v, hv, hP⟩
    have hv1 : v ∘ Fin.castAdd m₂ ∈ Real.unitCube m₁ :=
      Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hv (Fin.castAdd m₂ i)
    have hv2 : v ∘ Fin.natAdd m₁ ∈ Real.unitCube m₂ :=
      Real.mem_unitCube_iff.mpr fun j ↦ Real.mem_unitCube_iff.mp hv (Fin.natAdd m₁ j)
    refine ⟨v ∘ Fin.castAdd m₂, hv1, v ∘ Fin.natAdd m₁, hv2, ?_⟩
    rwa [show Fin.append (v ∘ Fin.castAdd m₂) (v ∘ Fin.natAdd m₁) = v from by
      ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp]
  · rintro ⟨v₁, hv₁, v₂, hv₂, hP⟩
    exact ⟨Fin.append v₁ v₂, append_mem_unitCube_iff.mpr ⟨hv₁, hv₂⟩, hP⟩

private lemma append_reassoc_cast {n k m : ℕ} (u : Fin n → ℝ) (w : Fin k → ℝ) (v : Fin m → ℝ) :
    Fin.append u (Fin.append w v) ∘ Fin.cast (Nat.add_assoc n k m) =
      Fin.append (Fin.append u w) v := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) i
  · rw [Function.comp_apply, Fin.append_left]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i₁
    · rw [show Fin.cast (Nat.add_assoc n k m) (Fin.castAdd m (Fin.castAdd k i₀)) =
          Fin.castAdd (k + m) i₀ by ext; rfl, Fin.append_left, Fin.append_left]
    · rw [show Fin.cast (Nat.add_assoc n k m) (Fin.castAdd m (Fin.natAdd n j₀)) =
          Fin.natAdd n (Fin.castAdd m j₀) by ext; simp,
        Fin.append_right, Fin.append_left, Fin.append_right]
  · rw [Function.comp_apply, show Fin.cast (Nat.add_assoc n k m) (Fin.natAdd (n + k) j) =
        Fin.natAdd n (Fin.natAdd k j) by ext; simp [Nat.add_assoc],
      Fin.append_right, Fin.append_right, Fin.append_right]

namespace IsCompactProj

variable {C : FunctionFamily}

lemma of_eq {n : ℕ} {S T : Set (Fin n → ℝ)} (hS : IsCompactProj C S) (h : S = T) :
    IsCompactProj C T := h ▸ hS

lemma of_isCompactQF {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsCompactQF C B) :
    IsCompactProj C B :=
  ⟨0, B, hB, by
    ext u; simp only [Set.mem_ofPred_eq]
    have h0 : ∀ v : Fin 0 → ℝ, Fin.append u v = u := fun v ↦ funext (Fin.append_left u v)
    exact ⟨fun hu ↦ ⟨0, IsQuasianalyticClass.zero_mem_unitCube 0, by rwa [h0]⟩,
      fun ⟨v, _, hv⟩ ↦ by rwa [h0] at hv⟩⟩

lemma subset_unitCube {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompactProj C T) :
    T ⊆ Real.unitCube n := by
  rcases hT with ⟨m, B, hB, rfl⟩
  rintro u ⟨v, _, hmem⟩
  exact (append_mem_unitCube_iff.mp (hB.subset_unitCube hmem)).1

lemma empty {n : ℕ} : IsCompactProj C (∅ : Set (Fin n → ℝ)) :=
  of_isCompactQF IsCompactQF.empty

lemma unitCube {n : ℕ} : IsCompactProj C (Real.unitCube n) :=
  of_isCompactQF IsCompactQF.unitCube

lemma openHalfCube (hC : IsQuasianalyticClass C) {n : ℕ} :
    IsCompactProj C (Real.openHalfCube n) :=
  of_isCompactQF (IsCompactQF.openHalfCube hC n)

lemma union (hC : IsQuasianalyticClass C) {n : ℕ} {T₁ T₂ : Set (Fin n → ℝ)}
    (h₁ : IsCompactProj C T₁) (h₂ : IsCompactProj C T₂) :
    IsCompactProj C (T₁ ∪ T₂) := by
  rcases h₁ with ⟨m₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨m₂, B₂, hB₂, rfl⟩
  refine ⟨m₁ + m₂, _, (hB₁.preimage_coord hC (leftBlock n m₁ m₂)).union
    (hB₂.preimage_coord hC (rightBlock n m₁ m₂)), ?_⟩
  ext u
  simp only [Set.mem_union, Set.mem_ofPred_eq, exists_mem_unitCube_split,
    append_comp_leftBlock, append_comp_rightBlock, append_mem_unitCube_iff]
  constructor
  · rintro (⟨v₁, hv₁, hmem⟩ | ⟨v₂, hv₂, hmem⟩)
    · have hu := (append_mem_unitCube_iff.mp (hB₁.subset_unitCube hmem)).1
      exact ⟨v₁, hv₁, 0, IsQuasianalyticClass.zero_mem_unitCube m₂,
        Or.inl ⟨⟨hu, hv₁, IsQuasianalyticClass.zero_mem_unitCube m₂⟩, hmem⟩⟩
    · have hu := (append_mem_unitCube_iff.mp (hB₂.subset_unitCube hmem)).1
      exact ⟨0, IsQuasianalyticClass.zero_mem_unitCube m₁, v₂, hv₂,
        Or.inr ⟨⟨hu, IsQuasianalyticClass.zero_mem_unitCube m₁, hv₂⟩, hmem⟩⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, ⟨_, hmem⟩ | ⟨_, hmem⟩⟩
    · exact Or.inl ⟨v₁, hv₁, hmem⟩
    · exact Or.inr ⟨v₂, hv₂, hmem⟩

lemma inter (hC : IsQuasianalyticClass C) {n : ℕ} {T₁ T₂ : Set (Fin n → ℝ)}
    (h₁ : IsCompactProj C T₁) (h₂ : IsCompactProj C T₂) :
    IsCompactProj C (T₁ ∩ T₂) := by
  rcases h₁ with ⟨m₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨m₂, B₂, hB₂, rfl⟩
  refine ⟨m₁ + m₂, _, (hB₁.preimage_coord hC (leftBlock n m₁ m₂)).inter
    (hB₂.preimage_coord hC (rightBlock n m₁ m₂)), ?_⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, exists_mem_unitCube_split,
    append_comp_leftBlock, append_comp_rightBlock, append_mem_unitCube_iff]
  constructor
  · rintro ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩
    have hu := (append_mem_unitCube_iff.mp (hB₁.subset_unitCube h1)).1
    exact ⟨v₁, hv₁, v₂, hv₂, ⟨⟨hu, hv₁, hv₂⟩, h1⟩, ⟨⟨hu, hv₁, hv₂⟩, h2⟩⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩

lemma finset_biInter (hC : IsQuasianalyticClass C) {n : ℕ} {ι : Type*} (s : Finset ι)
    {T : ι → Set (Fin n → ℝ)} (hT : ∀ i ∈ s, IsCompactProj C (T i)) :
    IsCompactProj C (Real.unitCube n ∩ ⋂ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsCompactProj.unitCube.of_eq (by ext; simp)
  | insert a s ha ih =>
    refine ((hT a (Finset.mem_insert_self a s)).inter hC
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
    exact ⟨fun ⟨hza, hzu, hzs⟩ ↦ ⟨hzu, fun i hi ↦ hi.elim (fun h ↦ h ▸ hza) (hzs i)⟩,
      fun ⟨hzu, hall⟩ ↦ ⟨hall a (Or.inl rfl), hzu, fun i hi ↦ hall i (Or.inr hi)⟩⟩

lemma preimage_coord (hC : IsQuasianalyticClass C) {n k : ℕ} {T : Set (Fin k → ℝ)}
    (hT : IsCompactProj C T) (σ : Fin k → Fin n) :
    IsCompactProj C {u ∈ Real.unitCube n | u ∘ σ ∈ T} := by
  rcases hT with ⟨m, B, hB, rfl⟩
  let τ : Fin (k + m) → Fin (n + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m (σ i)) (Fin.natAdd n)
  have hτ : ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), Fin.append u v ∘ τ = Fin.append (u ∘ σ) v :=
    fun u v ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [τ]
  refine ⟨m, _, hB.preimage_coord hC τ, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, hτ, append_mem_unitCube_iff]
  exact ⟨fun ⟨hu, v, hv, hmem⟩ ↦ ⟨v, hv, ⟨hu, hv⟩, hmem⟩,
    fun ⟨v, hv, ⟨hu, _⟩, hmem⟩ ↦ ⟨hu, v, hv, hmem⟩⟩

lemma proj_append (hC : IsQuasianalyticClass C) {n k : ℕ} {T : Set (Fin (n + k) → ℝ)}
    (hT : IsCompactProj C T) :
    IsCompactProj C {u : Fin n → ℝ | ∃ w ∈ Real.unitCube k, Fin.append u w ∈ T} := by
  rcases hT with ⟨m, B, hB, rfl⟩
  refine ⟨k + m, _, hB.preimage_coord hC (Fin.cast (Nat.add_assoc n k m)), ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, exists_mem_unitCube_split, append_reassoc_cast,
    append_mem_unitCube_iff]
  constructor
  · rintro ⟨w, hw, v, hv, hmem⟩
    have hu := (append_mem_unitCube_iff.mp
      (append_mem_unitCube_iff.mp (hB.subset_unitCube hmem)).1).1
    exact ⟨w, hw, v, hv, ⟨hu, hw, hv⟩, hmem⟩
  · rintro ⟨w, hw, v, hv, _, hmem⟩
    exact ⟨w, hw, v, hv, hmem⟩

lemma proj_snoc (hC : IsQuasianalyticClass C) {n : ℕ} {T : Set (Fin (n + 1) → ℝ)}
    (hT : IsCompactProj C T) :
    IsCompactProj C {u : Fin n → ℝ | ∃ t ∈ Set.Icc (-1 : ℝ) 1, Fin.snoc u t ∈ T} := by
  have hsnoc : ∀ (u : Fin n → ℝ) (t : ℝ), Fin.append u ![t] = Fin.snoc u t := fun u t ↦ by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.snoc_last, show Fin.last n = Fin.natAdd n 0 by ext; simp, Fin.append_right]; rfl
    · rw [Fin.snoc_castSucc, show i.castSucc = Fin.castAdd 1 i by ext; rfl, Fin.append_left]
  refine (hT.proj_append hC (k := 1)).of_eq ?_
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hmem⟩
    refine ⟨w 0, Real.mem_unitCube_iff.mp hw 0, ?_⟩
    rwa [show w = ![w 0] from funext fun i ↦ by fin_cases i; rfl, hsnoc] at hmem
  · rintro ⟨t, ht, hmem⟩
    exact ⟨![t], Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; exact ht,
      by rwa [hsnoc]⟩

lemma to_isQAParametrizable (hC : IsQuasianalyticClass C) (hdiv : HasMonomialDivisionAtOrigin C)
    {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompactProj C T) :
    IsQAParametrizable C T := by
  rcases hT with ⟨m, B, hB, rfl⟩
  obtain ⟨R, k, ψ, _, hmap, hBeq⟩ := hC.parametrization_of_isCompactQF hdiv hB
  refine ⟨R, k, fun r w ↦ ψ r w ∘ Fin.castAdd m,
    fun r ↦ (IsQuasianalyticMap.coord hC (Fin.castAdd m)).comp hC (hmap r), ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨v, _, hmem⟩
    rw [hBeq] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨r, w, hw, hψw⟩
    refine ⟨r, w, hw, ?_⟩
    rw [hψw]; exact funext (Fin.append_left u v)
  · rintro ⟨r, w, hw, hwu⟩
    have hmem : ψ r w ∈ B := by rw [hBeq]; exact Set.mem_iUnion.mpr ⟨r, w, hw, rfl⟩
    have hv : ψ r w ∘ Fin.natAdd n ∈ Real.unitCube m :=
      Real.mem_unitCube_iff.mpr fun j ↦
        Real.mem_unitCube_iff.mp (hB.subset_unitCube hmem) (Fin.natAdd n j)
    refine ⟨ψ r w ∘ Fin.natAdd n, hv, ?_⟩
    rwa [show Fin.append u (ψ r w ∘ Fin.natAdd n) = ψ r w from by
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · rw [Fin.append_left, ← hwu]; rfl
      · rw [Fin.append_right]; rfl]

end IsCompactProj

/-! ### 5. Compactified term graphs and existential normal form -/

private def signCoord (b : Bool) (u : ℝ) : ℝ := if b then u else -u

private lemma isCompactQF_uncompactify_binop {C : FunctionFamily} (hC : IsQuasianalyticClass C)
    (isMul : Bool) :
    IsCompactQF C {z : Fin 3 → ℝ | z ∈ openHalfCube 3 ∧
      uncompactify (z 0) =
        if isMul then uncompactify (z 1) * uncompactify (z 2)
        else uncompactify (z 1) + uncompactify (z 2)} := by
  let S : (Fin 3 → Bool) → Set (Fin 3 → ℝ) := fun s ↦
    {z ∈ Real.unitCube 3 | z ∈ openHalfCube 3 ∧
      (∀ i : Fin 3, 0 ≤ signCoord (s i) (z i)) ∧
      if isMul then
        2 * z 0 * (1 - 2 * signCoord (s 1) (z 1)) * (1 - 2 * signCoord (s 2) (z 2)) =
          4 * z 1 * z 2 * (1 - 2 * signCoord (s 0) (z 0))
      else
        2 * z 0 * (1 - 2 * signCoord (s 1) (z 1)) * (1 - 2 * signCoord (s 2) (z 2)) =
          (2 * z 1 * (1 - 2 * signCoord (s 2) (z 2)) +
            2 * z 2 * (1 - 2 * signCoord (s 1) (z 1))) * (1 - 2 * signCoord (s 0) (z 0))}
  have hS : ∀ s : Fin 3 → Bool, IsCompactQF C (S s) := fun s ↦ by
    have hsc : ∀ i : Fin 3, (fun z : Fin 3 → ℝ ↦ signCoord (s i) (z i)) ∈ C 3 := fun i ↦ by
      cases s i
      · simpa [signCoord] using hC.neg (hC.proj i)
      · simpa [signCoord] using hC.proj i
    have hd : ∀ i : Fin 3, (fun z : Fin 3 → ℝ ↦ 1 - 2 * signCoord (s i) (z i)) ∈ C 3 := fun i ↦
      hC.sub (hC.const 3 1) (hC.smul 2 (hsc i))
    have hsign : IsCompactQF C {z ∈ Real.unitCube 3 | ∀ i : Fin 3, 0 ≤ signCoord (s i) (z i)} :=
      (IsCompactQF.finset_biInter Finset.univ fun i _ ↦
        IsCompactQF.leLocus hC (hC.const 3 0) (hsc i)).of_eq (by
          ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun i ↦ (h i).2⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun i ↦ ⟨hz, h i⟩⟩⟩)
    have hlhs : (fun z : Fin 3 → ℝ ↦
        2 * z 0 * (1 - 2 * signCoord (s 1) (z 1)) * (1 - 2 * signCoord (s 2) (z 2))) ∈ C 3 :=
      hC.mul (hC.mul (hC.smul 2 (hC.proj 0)) (hd 1)) (hd 2)
    have heq : IsCompactQF C {z ∈ Real.unitCube 3 |
        if isMul then
          2 * z 0 * (1 - 2 * signCoord (s 1) (z 1)) * (1 - 2 * signCoord (s 2) (z 2)) =
            4 * z 1 * z 2 * (1 - 2 * signCoord (s 0) (z 0))
        else
          2 * z 0 * (1 - 2 * signCoord (s 1) (z 1)) * (1 - 2 * signCoord (s 2) (z 2)) =
            (2 * z 1 * (1 - 2 * signCoord (s 2) (z 2)) +
              2 * z 2 * (1 - 2 * signCoord (s 1) (z 1))) * (1 - 2 * signCoord (s 0) (z 0))} := by
      cases isMul
      · exact IsCompactQF.eqLocus hC hlhs
          (hC.mul (hC.add (hC.mul (hC.smul 2 (hC.proj 1)) (hd 2))
            (hC.mul (hC.smul 2 (hC.proj 2)) (hd 1))) (hd 0))
      · exact IsCompactQF.eqLocus hC hlhs
          (hC.mul (hC.mul (hC.smul 4 (hC.proj 1)) (hC.proj 2)) (hd 0))
    refine (((IsCompactQF.openHalfCube hC 3).inter hsign).inter heq).of_eq ?_
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    exact ⟨fun ⟨⟨hh, _, hs⟩, _, he⟩ ↦ ⟨openHalfCube_subset_unitCube 3 hh, hh, hs, he⟩,
      fun ⟨hz, hh, hs, he⟩ ↦ ⟨⟨hh, hz, hs⟩, hz, he⟩⟩
  refine (IsCompactQF.finset_biUnion Finset.univ fun s _ ↦ hS s).of_eq ?_
  ext z
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, S]
  have hden_pos : ∀ {u : ℝ}, u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → 0 < 1 - 2 * |u| :=
    fun {u} hu ↦ by
      have : |u| < 1 / 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩; linarith
  have habs_eq : ∀ {b : Bool} {u : ℝ}, 0 ≤ signCoord b u → signCoord b u = |u| := fun {b} {u} h ↦ by
    cases b
    · simp only [signCoord, Bool.false_eq_true, ↓reduceIte, Left.nonneg_neg_iff] at h ⊢
      exact (abs_of_nonpos h).symm
    · simp only [signCoord, ↓reduceIte] at h ⊢
      exact (abs_of_nonneg h).symm
  constructor
  · rintro ⟨s, _, hh, hsc, heq⟩
    refine ⟨hh, ?_⟩
    have h0 := habs_eq (hsc 0); have h1 := habs_eq (hsc 1); have h2 := habs_eq (hsc 2)
    have hd0 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 0))
    have hd1 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 1))
    have hd2 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 2))
    cases isMul <;> simp only [↓reduceIte, Bool.false_eq_true] at heq ⊢ <;>
      rw [h0, h1, h2] at heq <;> simp only [uncompactify_def] <;>
      field_simp [hd0, hd1, hd2] <;> linarith
  · rintro ⟨hh, heq⟩
    let s : Fin 3 → Bool := fun i ↦ decide (0 ≤ z i)
    have hsc : ∀ i : Fin 3, 0 ≤ signCoord (s i) (z i) := fun i ↦ by
      dsimp only [s, signCoord]
      by_cases h : 0 ≤ z i
      · simp [h]
      · simp [h]; linarith
    have h0 := habs_eq (hsc 0); have h1 := habs_eq (hsc 1); have h2 := habs_eq (hsc 2)
    have hd0 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 0))
    have hd1 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 1))
    have hd2 := ne_of_gt (hden_pos (mem_openHalfCube_iff.mp hh 2))
    refine ⟨s, openHalfCube_subset_unitCube 3 hh, hh, hsc, ?_⟩
    cases isMul <;> simp only [↓reduceIte, Bool.false_eq_true] at heq ⊢ <;>
      rw [h0, h1, h2] <;> simp only [uncompactify_def] at heq <;>
      field_simp [hd0, hd1, hd2] at heq <;> linarith

private lemma isCompactProj_compactify_graph_isTermFun {C : FunctionFamily}
    (hC : IsQuasianalyticClass C) {n : ℕ} {t : (Fin n → ℝ) → ℝ}
    (ht : IsTermFun (restrictedQuasianalyticFamily C) t) :
    IsCompactProj C {z : Fin (n + 1) → ℝ | z ∈ openHalfCube (n + 1) ∧
      z (Fin.last n) = compactify (t (uncompactifyPi (Fin.init z)))} := by
  induction ht with
  | proj i =>
    refine IsCompactProj.of_isCompactQF (((IsCompactQF.openHalfCube hC (n + 1)).inter
      (IsCompactQF.eqLocus hC (hC.proj (Fin.last n)) (hC.proj i.castSucc))).of_eq ?_)
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, _, heq⟩
      refine ⟨hz, ?_⟩
      have hi : z i.castSucc ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        mem_openHalfCube_iff.mp hz i.castSucc
      simpa [uncompactifyPi_apply, Fin.init_def, compactify_uncompactify hi] using heq
    · rintro ⟨hz, heq⟩
      have hi : z i.castSucc ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        mem_openHalfCube_iff.mp hz i.castSucc
      refine ⟨hz, openHalfCube_subset_unitCube (n + 1) hz, ?_⟩
      simpa [uncompactifyPi_apply, Fin.init_def, compactify_uncompactify hi] using heq
  | const r =>
    refine IsCompactProj.of_isCompactQF (((IsCompactQF.openHalfCube hC (n + 1)).inter
      (IsCompactQF.eqLocus hC (hC.proj (Fin.last n)) (hC.const (n + 1) (compactify r)))).of_eq ?_)
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz, _, heq⟩ ↦ ⟨hz, heq⟩,
      fun ⟨hz, heq⟩ ↦ ⟨hz, openHalfCube_subset_unitCube (n + 1) hz, heq⟩⟩
  | @add f g _ _ ihf ihg =>
    let σf : Fin (n + 1) → Fin ((n + 1) + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i.castSucc) (Fin.natAdd (n + 1) 0)
    let σg : Fin (n + 1) → Fin ((n + 1) + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i.castSucc) (Fin.natAdd (n + 1) 1)
    let σop : Fin 3 → Fin ((n + 1) + 2) :=
      ![Fin.castAdd 2 (Fin.last n), Fin.natAdd (n + 1) 0, Fin.natAdd (n + 1) 1]
    have hT := (((ihf.preimage_coord hC σf).inter hC (ihg.preimage_coord hC σg)).inter hC
      (IsCompactProj.of_isCompactQF ((isCompactQF_uncompactify_binop hC false).preimage_coord hC
        σop))).proj_append hC (k := 2)
    refine hT.of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Bool.false_eq_true, ↓reduceIte]
    have hcomp_f : ∀ w : Fin 2 → ℝ, Fin.append z w ∘ σf = Fin.snoc (Fin.init z) (w 0) := fun w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σf, Fin.init_def]
    have hcomp_g : ∀ w : Fin 2 → ℝ, Fin.append z w ∘ σg = Fin.snoc (Fin.init z) (w 1) := fun w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σg, Fin.init_def]
    have hcomp_op : ∀ w : Fin 2 → ℝ,
        Fin.append z w ∘ σop = ![z (Fin.last n), w 0, w 1] := fun w ↦ by
      ext j; fin_cases j <;> simp [σop]
    constructor
    · rintro ⟨w, _, ⟨⟨_, hwf, hwfeq⟩, _, _, hwgeq⟩, _, hop_mem, hop_eq⟩
      rw [hcomp_f] at hwf hwfeq; rw [hcomp_g] at hwgeq; rw [hcomp_op] at hop_mem hop_eq
      simp only [Fin.snoc_last, Fin.init_snoc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hwfeq hwgeq hop_eq
      have hz_mem : z ∈ openHalfCube (n + 1) := mem_openHalfCube_iff.mpr fun j ↦
        Fin.lastCases (by simpa using mem_openHalfCube_iff.mp hop_mem 0)
          (fun i ↦ by simpa [Fin.init_def] using mem_openHalfCube_iff.mp hwf i.castSucc) j
      refine ⟨hz_mem, ?_⟩
      rw [hwfeq, hwgeq, uncompactify_compactify, uncompactify_compactify] at hop_eq
      rw [← compactify_uncompactify (mem_openHalfCube_iff.mp hz_mem (Fin.last n)), hop_eq]
    · rintro ⟨hz, heq⟩
      let w : Fin 2 → ℝ :=
        ![compactify (f (uncompactifyPi (Fin.init z))),
          compactify (g (uncompactifyPi (Fin.init z)))]
      have hw_cube : w ∈ Real.unitCube 2 := Real.mem_unitCube_iff.mpr fun j ↦ by
        fin_cases j
        · exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
        · exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
      have hzw_cube : Fin.append z w ∈ Real.unitCube ((n + 1) + 2) :=
        append_mem_unitCube_iff.mpr ⟨openHalfCube_subset_unitCube (n + 1) hz, hw_cube⟩
      refine ⟨w, hw_cube, ⟨⟨hzw_cube, ?_, ?_⟩, hzw_cube, ?_, ?_⟩, hzw_cube, ?_, ?_⟩
      · rw [hcomp_f]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [w] using compactify_mem_Ioo _
        · simpa [Fin.init_def] using mem_openHalfCube_iff.mp hz i.castSucc
      · rw [hcomp_f]; simp [w]
      · rw [hcomp_g]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [w] using compactify_mem_Ioo _
        · simpa [Fin.init_def] using mem_openHalfCube_iff.mp hz i.castSucc
      · rw [hcomp_g]; simp [w]
      · rw [hcomp_op]; refine mem_openHalfCube_iff.mpr fun j ↦ by
          fin_cases j
          · exact mem_openHalfCube_iff.mp hz (Fin.last n)
          · exact compactify_mem_Ioo _
          · exact compactify_mem_Ioo _
      · rw [hcomp_op]; simp [w, heq, uncompactify_compactify]
  | @mul f g _ _ ihf ihg =>
    let σf : Fin (n + 1) → Fin ((n + 1) + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i.castSucc) (Fin.natAdd (n + 1) 0)
    let σg : Fin (n + 1) → Fin ((n + 1) + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i.castSucc) (Fin.natAdd (n + 1) 1)
    let σop : Fin 3 → Fin ((n + 1) + 2) :=
      ![Fin.castAdd 2 (Fin.last n), Fin.natAdd (n + 1) 0, Fin.natAdd (n + 1) 1]
    have hT := (((ihf.preimage_coord hC σf).inter hC (ihg.preimage_coord hC σg)).inter hC
      (IsCompactProj.of_isCompactQF ((isCompactQF_uncompactify_binop hC true).preimage_coord hC
        σop))).proj_append hC (k := 2)
    refine hT.of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ↓reduceIte]
    have hcomp_f : ∀ w : Fin 2 → ℝ, Fin.append z w ∘ σf = Fin.snoc (Fin.init z) (w 0) := fun w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σf, Fin.init_def]
    have hcomp_g : ∀ w : Fin 2 → ℝ, Fin.append z w ∘ σg = Fin.snoc (Fin.init z) (w 1) := fun w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σg, Fin.init_def]
    have hcomp_op : ∀ w : Fin 2 → ℝ,
        Fin.append z w ∘ σop = ![z (Fin.last n), w 0, w 1] := fun w ↦ by
      ext j; fin_cases j <;> simp [σop]
    constructor
    · rintro ⟨w, _, ⟨⟨_, hwf, hwfeq⟩, _, _, hwgeq⟩, _, hop_mem, hop_eq⟩
      rw [hcomp_f] at hwf hwfeq; rw [hcomp_g] at hwgeq; rw [hcomp_op] at hop_mem hop_eq
      simp only [Fin.snoc_last, Fin.init_snoc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hwfeq hwgeq hop_eq
      have hz_mem : z ∈ openHalfCube (n + 1) := mem_openHalfCube_iff.mpr fun j ↦
        Fin.lastCases (by simpa using mem_openHalfCube_iff.mp hop_mem 0)
          (fun i ↦ by simpa [Fin.init_def] using mem_openHalfCube_iff.mp hwf i.castSucc) j
      refine ⟨hz_mem, ?_⟩
      rw [hwfeq, hwgeq, uncompactify_compactify, uncompactify_compactify] at hop_eq
      rw [← compactify_uncompactify (mem_openHalfCube_iff.mp hz_mem (Fin.last n)), hop_eq]
    · rintro ⟨hz, heq⟩
      let w : Fin 2 → ℝ :=
        ![compactify (f (uncompactifyPi (Fin.init z))),
          compactify (g (uncompactifyPi (Fin.init z)))]
      have hw_cube : w ∈ Real.unitCube 2 := Real.mem_unitCube_iff.mpr fun j ↦ by
        fin_cases j
        · exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
        · exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
      have hzw_cube : Fin.append z w ∈ Real.unitCube ((n + 1) + 2) :=
        append_mem_unitCube_iff.mpr ⟨openHalfCube_subset_unitCube (n + 1) hz, hw_cube⟩
      refine ⟨w, hw_cube, ⟨⟨hzw_cube, ?_, ?_⟩, hzw_cube, ?_, ?_⟩, hzw_cube, ?_, ?_⟩
      · rw [hcomp_f]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [w] using compactify_mem_Ioo _
        · simpa [Fin.init_def] using mem_openHalfCube_iff.mp hz i.castSucc
      · rw [hcomp_f]; simp [w]
      · rw [hcomp_g]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [w] using compactify_mem_Ioo _
        · simpa [Fin.init_def] using mem_openHalfCube_iff.mp hz i.castSucc
      · rw [hcomp_g]; simp [w]
      · rw [hcomp_op]; refine mem_openHalfCube_iff.mpr fun j ↦ by
          fin_cases j
          · exact mem_openHalfCube_iff.mp hz (Fin.last n)
          · exact compactify_mem_Ioo _
          · exact compactify_mem_Ioo _
      · rw [hcomp_op]; simp [w, heq, uncompactify_compactify]
  | @apply k f hf args _ ih =>
    rcases mem_restrictedQuasianalyticFamily_iff.mp hf with ⟨g, hg, rfl⟩
    let M : ℕ := (n + 1) + k
    -- Coordinate maps on Fin M = Fin ((n + 1) + k) holding (z, w).
    let σarg : Fin k → Fin (n + 1) → Fin M := fun j ↦
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd k i.castSucc) (Fin.natAdd (n + 1) j)
    have hArgs : IsCompactProj C (Real.unitCube M ∩
        ⋂ j ∈ (Finset.univ : Finset (Fin k)),
          {p ∈ Real.unitCube M | p ∘ σarg j ∈ {z' : Fin (n + 1) → ℝ |
            z' ∈ openHalfCube (n + 1) ∧
            z' (Fin.last n) = compactify (args j (uncompactifyPi (Fin.init z')))}}) :=
      IsCompactProj.finset_biInter hC Finset.univ fun j _ ↦ (ih j).preimage_coord hC (σarg j)
    -- Case 1: all |w j| ≤ 1/4, introduce y ∈ unitCube k with y j = uncompactify (w j) and
    -- z_last = compactify (g y).
    let M' : ℕ := M + k
    have hRel_y : ∀ j : Fin k, IsCompactQF C {q ∈ Real.unitCube M' |
        (0 ≤ q (Fin.castAdd k (Fin.natAdd (n + 1) j)) ∧
          q (Fin.natAdd M j) * (1 - 2 * q (Fin.castAdd k (Fin.natAdd (n + 1) j))) =
            2 * q (Fin.castAdd k (Fin.natAdd (n + 1) j))) ∨
        (q (Fin.castAdd k (Fin.natAdd (n + 1) j)) < 0 ∧
          q (Fin.natAdd M j) * (1 + 2 * q (Fin.castAdd k (Fin.natAdd (n + 1) j))) =
            2 * q (Fin.castAdd k (Fin.natAdd (n + 1) j)))} := fun j ↦ by
      let wj : (Fin M' → ℝ) → ℝ := fun q ↦ q (Fin.castAdd k (Fin.natAdd (n + 1) j))
      let yj : (Fin M' → ℝ) → ℝ := fun q ↦ q (Fin.natAdd M j)
      have hwj : wj ∈ C M' := hC.proj _
      have hyj : yj ∈ C M' := hC.proj _
      have hpos := (IsCompactQF.leLocus hC (hC.const M' 0) hwj).inter
        (IsCompactQF.eqLocus hC (hC.mul hyj (hC.sub (hC.const M' 1) (hC.smul 2 hwj)))
          (hC.smul 2 hwj))
      have hneg := (IsCompactQF.ltLocus hC hwj (hC.const M' 0)).inter
        (IsCompactQF.eqLocus hC (hC.mul hyj (hC.add (hC.const M' 1) (hC.smul 2 hwj)))
          (hC.smul 2 hwj))
      exact (hpos.union hneg).of_eq (by
        ext q; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, wj, yj]; tauto)
    let gLift : (Fin M' → ℝ) → ℝ := fun q ↦ g (q ∘ Fin.natAdd M)
    have hgLift : gLift ∈ C M' := hC.comp_coord hg (Fin.natAdd M)
    let zLast : (Fin M' → ℝ) → ℝ := fun q ↦ q (Fin.castAdd k (Fin.castAdd k (Fin.last n)))
    have hzLast : zLast ∈ C M' := hC.proj _
    have hRel_g : IsCompactQF C {q ∈ Real.unitCube M' |
        (0 ≤ gLift q ∧ 2 * zLast q * (1 + gLift q) = gLift q) ∨
        (gLift q < 0 ∧ 2 * zLast q * (1 - gLift q) = gLift q)} := by
      have hpos := (IsCompactQF.leLocus hC (hC.const M' 0) hgLift).inter
        (IsCompactQF.eqLocus hC (hC.mul (hC.smul 2 hzLast) (hC.add (hC.const M' 1) hgLift)) hgLift)
      have hneg := (IsCompactQF.ltLocus hC hgLift (hC.const M' 0)).inter
        (IsCompactQF.eqLocus hC (hC.mul (hC.smul 2 hzLast) (hC.sub (hC.const M' 1) hgLift)) hgLift)
      exact (hpos.union hneg).of_eq (by
        ext q; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
    have hInQuarter : IsCompactQF C (Real.unitCube M ∩ ⋂ j ∈ (Finset.univ : Finset (Fin k)),
        {p ∈ Real.unitCube M | (-1 / 4 : ℝ) ≤ p (Fin.natAdd (n + 1) j) ∧
          p (Fin.natAdd (n + 1) j) ≤ 1 / 4}) :=
      IsCompactQF.finset_biInter Finset.univ fun j _ ↦
        ((IsCompactQF.leLocus hC (hC.const M (-1 / 4)) (hC.proj (Fin.natAdd (n + 1) j))).inter
          (IsCompactQF.leLocus hC (hC.proj (Fin.natAdd (n + 1) j)) (hC.const M (1 / 4)))).of_eq
          (by ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
    have hCase1_inner : IsCompactQF C _ :=
      (IsCompactQF.finset_biInter Finset.univ fun j _ ↦ hRel_y j).inter hRel_g
    have hCase1 : IsCompactProj C _ :=
      (IsCompactProj.of_isCompactQF hInQuarter).inter hC
        ((IsCompactProj.of_isCompactQF hCase1_inner).proj_append hC (k := k))
    -- Case 2: some |w j| > 1/4 and z_last = 0.
    have hOutQuarter : IsCompactQF C (⋃ j ∈ (Finset.univ : Finset (Fin k)),
        {p ∈ Real.unitCube M | p (Fin.natAdd (n + 1) j) < -1 / 4 ∨
          1 / 4 < p (Fin.natAdd (n + 1) j)}) :=
      IsCompactQF.finset_biUnion Finset.univ fun j _ ↦
        ((IsCompactQF.ltLocus hC (hC.proj (Fin.natAdd (n + 1) j)) (hC.const M (-1 / 4))).union
          (IsCompactQF.ltLocus hC (hC.const M (1 / 4)) (hC.proj (Fin.natAdd (n + 1) j)))).of_eq
          (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, M]; tauto)
    have hCase2 : IsCompactProj C _ := IsCompactProj.of_isCompactQF (hOutQuarter.inter
      (IsCompactQF.eqLocus hC (hC.proj (Fin.castAdd k (Fin.last n))) (hC.const M 0)))
    have hZOpen : IsCompactProj C _ :=
      IsCompactProj.of_isCompactQF ((IsCompactQF.openHalfCube hC (n + 1)).preimage_coord hC
        (Fin.castAdd k))
    have hAll : IsCompactProj C _ :=
      ((hZOpen.inter hC hArgs).inter hC (hCase1.union hC hCase2)).proj_append hC (k := k)
    refine hAll.of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
      Finset.mem_univ, forall_true_left, exists_true_left]
    have hcomp_arg : ∀ (w : Fin k → ℝ) (j : Fin k),
        Fin.append z w ∘ σarg j = Fin.snoc (Fin.init z) (w j) := fun w j ↦ by
      ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> simp [σarg, Fin.init_def]
    constructor
    · rintro ⟨w, hw, ⟨⟨_, hz_open⟩, _, hargs_w⟩, hcase⟩
      have hzw_left : Fin.append z w ∘ Fin.castAdd k = z := funext (Fin.append_left z w)
      rw [hzw_left] at hz_open
      refine ⟨hz_open, ?_⟩
      have hw_eq : ∀ j : Fin k,
          w j = compactify (args j (uncompactifyPi (Fin.init z))) := fun j ↦ by
        have hj := (hargs_w j).2
        rw [hcomp_arg] at hj
        simpa using hj.2
      have harg_mem : ∀ j : Fin k,
          |w j| ≤ 1 / 4 ↔ |args j (uncompactifyPi (Fin.init z))| ≤ 1 := fun j ↦ by
        rw [hw_eq j, abs_compactify_le_quarter_iff]
      rcases hcase with ⟨⟨_, hin⟩, y, hy, ⟨_, hy_rel⟩, _, hg_rel⟩ | ⟨⟨j₀, _, hout⟩, _, hz0⟩
      · have hy_eq : ∀ j : Fin k, y j = args j (uncompactifyPi (Fin.init z)) := fun j ↦ by
          have hwj_mem : w j ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
            rw [hw_eq j]; exact compactify_mem_Ioo _
          have hj := (hy_rel j).2
          simp only [Fin.append_left, Fin.append_right] at hj
          have hunc := (uncompactify_eq_iff hwj_mem (y j)).mpr hj
          rw [hunc, hw_eq j, uncompactify_compactify]
        have hin_cube : (fun j ↦ args j (uncompactifyPi (Fin.init z))) ∈ Real.unitCube k :=
          Real.mem_unitCube_iff.mpr fun j ↦ by
            rw [← hy_eq j]; exact Real.mem_unitCube_iff.mp hy j
        rw [Set.indicator_of_mem hin_cube g]
        have hgy_eq : gLift (Fin.append (Fin.append z w) y) =
            g (fun j ↦ args j (uncompactifyPi (Fin.init z))) := by
          dsimp only [gLift]
          congr 1; ext j; simp [hy_eq j]
        have hz_eq : zLast (Fin.append (Fin.append z w) y) = z (Fin.last n) := by
          simp [zLast]
        rw [hgy_eq, hz_eq] at hg_rel
        exact (compactify_eq_iff _ _).mpr hg_rel
      · have hout_cube : (fun j ↦ args j (uncompactifyPi (Fin.init z))) ∉ Real.unitCube k := by
          intro hmem
          have h1 : |args j₀ (uncompactifyPi (Fin.init z))| ≤ 1 :=
            abs_le.mpr (Real.mem_unitCube_iff.mp hmem j₀)
          have hq : |w j₀| ≤ 1 / 4 := (harg_mem j₀).mpr h1
          have ⟨hl, hr⟩ := abs_le.mp hq
          simp only [Fin.append_right] at hout
          rcases hout with h | h <;> linarith
        rw [Set.indicator_of_notMem hout_cube g, compactify_zero]
        simpa using hz0
    · rintro ⟨hz_open, hz_eq⟩
      let w : Fin k → ℝ := fun j ↦ compactify (args j (uncompactifyPi (Fin.init z)))
      have hw_cube : w ∈ Real.unitCube k := Real.mem_unitCube_iff.mpr fun j ↦
        ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
          (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
      have hzw_cube : Fin.append z w ∈ Real.unitCube M :=
        append_mem_unitCube_iff.mpr ⟨openHalfCube_subset_unitCube (n + 1) hz_open, hw_cube⟩
      refine ⟨w, hw_cube, ⟨⟨hzw_cube, ?_⟩, hzw_cube, fun j ↦ ⟨hzw_cube, ?_⟩⟩, ?_⟩
      · simpa [funext (Fin.append_left z w)] using hz_open
      · rw [hcomp_arg]
        constructor
        · refine mem_openHalfCube_iff.mpr fun i ↦ Fin.lastCases ?_ (fun a ↦ ?_) i
          · simpa [w] using compactify_mem_Ioo _
          · simpa [Fin.init_def] using mem_openHalfCube_iff.mp hz_open a.castSucc
        · simp [w]
      · by_cases hin_cube : (fun j ↦ args j (uncompactifyPi (Fin.init z))) ∈ Real.unitCube k
        · left
          let y : Fin k → ℝ := fun j ↦ args j (uncompactifyPi (Fin.init z))
          have hy_cube : y ∈ Real.unitCube k := hin_cube
          have hq_cube : Fin.append (Fin.append z w) y ∈ Real.unitCube M' :=
            append_mem_unitCube_iff.mpr ⟨hzw_cube, hy_cube⟩
          refine ⟨⟨hzw_cube, fun j ↦ ⟨hzw_cube, ?_⟩⟩, y, hy_cube,
            ⟨hq_cube, fun j ↦ ⟨hq_cube, ?_⟩⟩, hq_cube, ?_⟩
          · have h1 : |y j| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hy_cube j)
            have hq : |w j| ≤ 1 / 4 := (abs_compactify_le_quarter_iff (y j)).mpr h1
            have ⟨hl, hr⟩ := abs_le.mp hq
            simp only [Fin.append_right]
            exact ⟨by linarith, by linarith⟩
          · simp only [Fin.append_left, Fin.append_right]
            exact (uncompactify_eq_iff (compactify_mem_Ioo (y j)) (y j)).mp
              (uncompactify_compactify (y j)).symm
          · rw [Set.indicator_of_mem hin_cube g] at hz_eq
            have hgy : gLift (Fin.append (Fin.append z w) y) = g y := by
              dsimp only [gLift]; congr 1; ext j; simp
            have hzl : zLast (Fin.append (Fin.append z w) y) = z (Fin.last n) := by simp [zLast]
            rw [hgy, hzl]
            exact (compactify_eq_iff (g y) (z (Fin.last n))).mp hz_eq
        · right
          have hex : ∃ j : Fin k, 1 < |args j (uncompactifyPi (Fin.init z))| := by
            by_contra hall; push Not at hall
            exact hin_cube (Real.mem_unitCube_iff.mpr fun j ↦ abs_le.mp (hall j))
          obtain ⟨j₀, hj₀⟩ := hex
          have hq : 1 / 4 < |w j₀| := by
            by_contra hle
            exact not_le.mpr hj₀ ((abs_compactify_le_quarter_iff _).mp (not_lt.mp hle))
          rw [Set.indicator_of_notMem hin_cube g, compactify_zero] at hz_eq
          refine ⟨⟨j₀, hzw_cube, ?_⟩, hzw_cube, by simpa using hz_eq⟩
          simp only [Fin.append_right]
          rcases lt_abs.mp hq with h | h
          · exact Or.inr h
          · exact Or.inl (by linarith)

private lemma isCompactProj_compactify_isQFDefinableIn {C : FunctionFamily}
    (hC : IsQuasianalyticClass C) {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsQFDefinableIn (restrictedQuasianalyticFamily C) A) :
    IsCompactProj C (compactifyPi '' A) ∧ IsCompactProj C (compactifyPi '' Aᶜ) := by
  induction hA with
  | @sublevel f g hf hg =>
    let σf : Fin (n + 1) → Fin (n + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i) (Fin.natAdd n 0)
    let σg : Fin (n + 1) → Fin (n + 2) :=
      Fin.snoc (fun i : Fin n ↦ Fin.castAdd 2 i) (Fin.natAdd n 1)
    have hGf := (isCompactProj_compactify_graph_isTermFun hC hf).preimage_coord hC σf
    have hGg := (isCompactProj_compactify_graph_isTermFun hC hg).preimage_coord hC σg
    have hcomp_f : ∀ (u : Fin n → ℝ) (w : Fin 2 → ℝ),
        Fin.append u w ∘ σf = Fin.snoc u (w 0) := fun u w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σf]
    have hcomp_g : ∀ (u : Fin n → ℝ) (w : Fin 2 → ℝ),
        Fin.append u w ∘ σg = Fin.snoc u (w 1) := fun u w ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [σg]
    have hle_cmp : IsCompactProj C {z ∈ Real.unitCube (n + 2) |
        z (Fin.natAdd n 0) ≤ z (Fin.natAdd n 1)} :=
      IsCompactProj.of_isCompactQF (IsCompactQF.leLocus hC (hC.proj _) (hC.proj _))
    have hlt_cmp : IsCompactProj C {z ∈ Real.unitCube (n + 2) |
        z (Fin.natAdd n 1) < z (Fin.natAdd n 0)} :=
      IsCompactProj.of_isCompactQF (IsCompactQF.ltLocus hC (hC.proj _) (hC.proj _))
    constructor
    · refine (((hGf.inter hC hGg).inter hC hle_cmp).proj_append hC (k := 2)).of_eq ?_
      ext u
      rw [compactifyPi_image_eq_openHalfCube_inter]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_basicSublevelSet_iff]
      constructor
      · rintro ⟨w, _, ⟨⟨_, hwf, hwfeq⟩, _, _, hwgeq⟩, _, hle⟩
        rw [hcomp_f] at hwf hwfeq; rw [hcomp_g] at hwgeq
        simp only [Fin.snoc_last, Fin.init_snoc, Fin.append_right] at hwfeq hwgeq hle
        have hu : u ∈ openHalfCube n := mem_openHalfCube_iff.mpr fun i ↦ by
          simpa using mem_openHalfCube_iff.mp hwf i.castSucc
        rw [hwfeq, hwgeq] at hle
        exact ⟨hu, compactify_strictMono.le_iff_le.mp hle⟩
      · rintro ⟨hu, hle⟩
        let w : Fin 2 → ℝ := ![compactify (f (uncompactifyPi u)), compactify (g (uncompactifyPi u))]
        have hw_cube : w ∈ Real.unitCube 2 := Real.mem_unitCube_iff.mpr fun j ↦ by
          fin_cases j <;> exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
        have huw : Fin.append u w ∈ Real.unitCube (n + 2) :=
          append_mem_unitCube_iff.mpr ⟨openHalfCube_subset_unitCube n hu, hw_cube⟩
        refine ⟨w, hw_cube, ⟨⟨huw, ?_, ?_⟩, huw, ?_, ?_⟩, huw, ?_⟩
        · rw [hcomp_f]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [w] using compactify_mem_Ioo _
          · simpa using mem_openHalfCube_iff.mp hu i
        · rw [hcomp_f]; simp [w]
        · rw [hcomp_g]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [w] using compactify_mem_Ioo _
          · simpa using mem_openHalfCube_iff.mp hu i
        · rw [hcomp_g]; simp [w]
        · simpa [w] using compactify_strictMono.monotone hle
    · refine (((hGf.inter hC hGg).inter hC hlt_cmp).proj_append hC (k := 2)).of_eq ?_
      ext u
      rw [compactifyPi_image_eq_openHalfCube_inter]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        mem_basicSublevelSet_iff, not_le]
      constructor
      · rintro ⟨w, _, ⟨⟨_, hwf, hwfeq⟩, _, _, hwgeq⟩, _, hlt⟩
        rw [hcomp_f] at hwf hwfeq; rw [hcomp_g] at hwgeq
        simp only [Fin.snoc_last, Fin.init_snoc, Fin.append_right] at hwfeq hwgeq hlt
        have hu : u ∈ openHalfCube n := mem_openHalfCube_iff.mpr fun i ↦ by
          simpa using mem_openHalfCube_iff.mp hwf i.castSucc
        rw [hwfeq, hwgeq] at hlt
        exact ⟨hu, compactify_strictMono.lt_iff_lt.mp hlt⟩
      · rintro ⟨hu, hlt⟩
        let w : Fin 2 → ℝ := ![compactify (f (uncompactifyPi u)), compactify (g (uncompactifyPi u))]
        have hw_cube : w ∈ Real.unitCube 2 := Real.mem_unitCube_iff.mpr fun j ↦ by
          fin_cases j <;> exact ⟨(compactify_mem_Ioo _).1.le.trans' (by norm_num),
            (compactify_mem_Ioo _).2.le.trans (by norm_num)⟩
        have huw : Fin.append u w ∈ Real.unitCube (n + 2) :=
          append_mem_unitCube_iff.mpr ⟨openHalfCube_subset_unitCube n hu, hw_cube⟩
        refine ⟨w, hw_cube, ⟨⟨huw, ?_, ?_⟩, huw, ?_, ?_⟩, huw, ?_⟩
        · rw [hcomp_f]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [w] using compactify_mem_Ioo _
          · simpa using mem_openHalfCube_iff.mp hu i
        · rw [hcomp_f]; simp [w]
        · rw [hcomp_g]; refine mem_openHalfCube_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [w] using compactify_mem_Ioo _
          · simpa using mem_openHalfCube_iff.mp hu i
        · rw [hcomp_g]; simp [w]
        · simpa [w] using compactify_strictMono hlt
  | empty =>
    refine ⟨IsCompactProj.empty.of_eq (by simp),
      (IsCompactProj.openHalfCube hC).of_eq (by
        rw [Set.compl_empty, compactifyPi_image_eq_openHalfCube_inter]; simp)⟩
  | univ =>
    refine ⟨(IsCompactProj.openHalfCube hC).of_eq (by
        rw [compactifyPi_image_eq_openHalfCube_inter]; simp),
      IsCompactProj.empty.of_eq (by simp)⟩
  | compl _ ih => exact ⟨ih.2, ih.1.of_eq (by rw [compl_compl])⟩
  | union _ _ ih₁ ih₂ =>
    refine ⟨(ih₁.1.union hC ih₂.1).of_eq (Set.image_union _ _ _).symm,
      (ih₁.2.inter hC ih₂.2).of_eq ?_⟩
    rw [Set.compl_union, Set.image_inter (compactifyPi_injective n)]
  | inter _ _ ih₁ ih₂ =>
    refine ⟨(ih₁.1.inter hC ih₂.1).of_eq (Set.image_inter (compactifyPi_injective n)).symm,
      (ih₁.2.union hC ih₂.2).of_eq ?_⟩
    rw [Set.compl_inter, Set.image_union]

/-! ### 6. Equivalence of existential definability and finite open-cube parametrization -/

private lemma isQFDefinableIn_finset_biInter {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | insert a s ha ih =>
    refine ((hA a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext x; simp

private lemma isExistentialDefinableIn_finset_biUnion {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (Fin n → ℝ)}
    (hA : ∀ i ∈ s, IsExistentialDefinableIn F (A i)) :
    IsExistentialDefinableIn F (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.empty.of_eq (by ext; simp)
  | insert a s ha ih =>
    refine ((hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext x; simp

private lemma isQFDefinableIn_compactify_eq {F : FunctionFamily} {n : ℕ} (i j : Fin n) :
    IsQFDefinableIn F {z : Fin n → ℝ | z j = compactify (z i)} := by
  have h1 := (IsQFDefinableIn.sublevel (F := F) (IsTermFun.const 0) (IsTermFun.proj i)).inter
    (IsQFDefinableIn.eqLocus
      (((IsTermFun.const 2).mul (IsTermFun.proj j)).mul
        ((IsTermFun.const 1).add (IsTermFun.proj i)))
      (IsTermFun.proj i))
  have h2 := (IsQFDefinableIn.ltLocus (F := F) (IsTermFun.proj i) (IsTermFun.const 0)).inter
    (IsQFDefinableIn.eqLocus
      (((IsTermFun.const 2).mul (IsTermFun.proj j)).mul
        ((IsTermFun.const 1).add ((IsTermFun.const (-1)).mul (IsTermFun.proj i))))
      (IsTermFun.proj i))
  refine (h1.union h2).of_eq ?_
  ext z
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_basicSublevelSet_iff,
    compactify_eq_iff]
  constructor <;> rintro (⟨h, heq⟩ | ⟨h, heq⟩)
  · exact Or.inl ⟨h, heq⟩
  · exact Or.inr ⟨h, by linarith⟩
  · exact Or.inl ⟨h, heq⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- Pulling back any existentially definable subset of `ℝ^n` along `compactifyPi` preserves
existential definability. -/
theorem IsExistentialDefinableIn.preimage_compactifyPi {F : FunctionFamily} {n : ℕ}
    {T : Set (Fin n → ℝ)} (hT : IsExistentialDefinableIn F T) :
    IsExistentialDefinableIn F (compactifyPi ⁻¹' T) := by
  rcases hT with ⟨m, A, hA, rfl⟩
  let σA : Fin (n + m) → Fin (n + (n + m)) :=
    Fin.addCases (fun i ↦ Fin.natAdd n (Fin.castAdd m i)) (fun j ↦ Fin.natAdd n (Fin.natAdd n j))
  have hEqs : IsQFDefinableIn F (⋂ i ∈ (Finset.univ : Finset (Fin n)),
      {z : Fin (n + (n + m)) → ℝ | z (Fin.natAdd n (Fin.castAdd m i)) =
        compactify (z (Fin.castAdd (n + m) i))}) :=
    isQFDefinableIn_finset_biInter Finset.univ fun i _ ↦ isQFDefinableIn_compactify_eq _ _
  refine ⟨n + m, _, (hA.preimage_coord σA).inter hEqs, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Fin.append (compactifyPi x) y, ?_, fun i ↦ by simp [compactifyPi_apply]⟩
    have hcomp : Fin.append x (Fin.append (compactifyPi x) y) ∘ σA =
        Fin.append (compactifyPi x) y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [σA]
    rwa [hcomp]
  · rintro ⟨w, hwA, hweq⟩
    refine ⟨w ∘ Fin.natAdd n, ?_⟩
    have hleft : w ∘ Fin.castAdd m = compactifyPi x := funext fun i ↦ by
      simpa [compactifyPi_apply] using hweq i
    have hcomp : Fin.append x w ∘ σA = Fin.append (compactifyPi x) (w ∘ Fin.natAdd n) := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Function.comp_apply, σA, Fin.addCases_left, Fin.append_right, Fin.append_left]
        exact congrFun hleft i
      · simp [σA]
    rwa [hcomp] at hwA

/-- Pushing forward any existentially definable subset of `ℝ^n` along `compactifyPi` preserves
existential definability. -/
theorem IsExistentialDefinableIn.image_compactifyPi {F : FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F (compactifyPi '' S) := by
  rcases hS with ⟨m, A, hA, rfl⟩
  let σA : Fin (n + m) → Fin (n + (n + m)) :=
    Fin.addCases (fun i ↦ Fin.natAdd n (Fin.castAdd m i)) (fun j ↦ Fin.natAdd n (Fin.natAdd n j))
  have hEqs : IsQFDefinableIn F (⋂ i ∈ (Finset.univ : Finset (Fin n)),
      {z : Fin (n + (n + m)) → ℝ | z (Fin.castAdd (n + m) i) =
        compactify (z (Fin.natAdd n (Fin.castAdd m i)))}) :=
    isQFDefinableIn_finset_biInter Finset.univ fun i _ ↦ isQFDefinableIn_compactify_eq _ _
  refine ⟨n + m, _, (hA.preimage_coord σA).inter hEqs, ?_⟩
  ext u
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    refine ⟨Fin.append x y, ?_, fun i ↦ by simp [compactifyPi_apply]⟩
    have hcomp : Fin.append (compactifyPi x) (Fin.append x y) ∘ σA = Fin.append x y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [σA]
    rwa [hcomp]
  · rintro ⟨w, hwA, hweq⟩
    refine ⟨w ∘ Fin.castAdd m, ⟨w ∘ Fin.natAdd n, ?_⟩, funext fun i ↦ by
      simpa [compactifyPi_apply] using (hweq i).symm⟩
    have hcomp : Fin.append u w ∘ σA = Fin.append (w ∘ Fin.castAdd m) (w ∘ Fin.natAdd n) := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [σA]
    rwa [hcomp] at hwA

/-- Every `IsQAParametrizable C` set is existentially definable in
`restrictedQuasianalyticFamily C`. -/
theorem IsQAParametrizable.isExistentialDefinableIn {C : FunctionFamily} {n : ℕ}
    {T : Set (Fin n → ℝ)} (hT : IsQAParametrizable C T) :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C) T := by
  rcases hT with ⟨R, k, ψ, hmap, rfl⟩
  refine (isExistentialDefinableIn_finset_biUnion (Finset.univ : Finset (Fin R))
    (A := fun r ↦ ψ r '' openUnitCube (k r)) fun r _ ↦ ?_).of_eq (by ext; simp)
  have hOpen : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ j ∈ (Finset.univ : Finset (Fin (k r))),
        {z : Fin (n + k r) → ℝ | (-1 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 1}) :=
    isQFDefinableIn_finset_biInter Finset.univ fun j _ ↦
      ((IsQFDefinableIn.ltLocus (IsTermFun.const (-1)) (IsTermFun.proj (Fin.natAdd n j))).inter
        (IsQFDefinableIn.ltLocus (IsTermFun.proj (Fin.natAdd n j)) (IsTermFun.const 1))).of_eq
        (by ext z; simp)
  have hEq : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {z : Fin (n + k r) → ℝ | z (Fin.castAdd (k r) i) =
          (Real.unitCube (k r)).indicator (fun w ↦ ψ r w i) (z ∘ Fin.natAdd n)}) :=
    isQFDefinableIn_finset_biInter Finset.univ fun i _ ↦
      IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.castAdd (k r) i))
        ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily
          ((hmap r).1 i))).comp_coord (Fin.natAdd n))
  refine ⟨k r, _, hOpen.inter hEq, ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, fun j ↦ by simpa using mem_openUnitCube_iff.mp hw j, fun i ↦ ?_⟩
    have hcomp : Fin.append (ψ r w) w ∘ Fin.natAdd n = w := funext (Fin.append_right _ _)
    rw [Fin.append_left, hcomp, Set.indicator_of_mem (openUnitCube_subset_unitCube (k r) hw)]
  · rintro ⟨w, hw, hweq⟩
    have hw_open : w ∈ openUnitCube (k r) := mem_openUnitCube_iff.mpr fun j ↦ by
      simpa using hw j
    refine ⟨w, hw_open, funext fun i ↦ ?_⟩
    have hcomp : Fin.append x w ∘ Fin.natAdd n = w := funext (Fin.append_right x w)
    have hi := hweq i
    rw [Fin.append_left, hcomp, Set.indicator_of_mem (openUnitCube_subset_unitCube (k r) hw_open)]
      at hi
    exact hi.symm

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-- **Existential normal form via compactification**: a subset `S ⊆ ℝ^n` is existentially
definable in `restrictedQuasianalyticFamily C` iff `compactifyPi '' S` is `IsQAParametrizable C`.
-/
theorem isExistentialDefinableIn_iff_isQAParametrizable (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S ↔
      IsQAParametrizable C (compactifyPi '' S) := by
  constructor
  · rintro ⟨m, A, hA, rfl⟩
    have hCA := (isCompactProj_compactify_isQFDefinableIn hC hA).1
    have hProj : IsCompactProj C (compactifyPi ''
        {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A}) := by
      refine (hCA.proj_append hC (k := m)).of_eq ?_
      ext u
      simp only [Set.mem_ofPred_eq, compactifyPi_image_eq_openHalfCube_inter, Set.mem_inter_iff,
        Set.mem_preimage]
      constructor
      · rintro ⟨v, _, hmem⟩
        have hopen := hmem.1
        have hu : u ∈ openHalfCube n := mem_openHalfCube_iff.mpr fun i ↦ by
          simpa [Fin.append_left] using mem_openHalfCube_iff.mp hopen (Fin.castAdd m i)
        refine ⟨hu, uncompactifyPi v, ?_⟩
        have hcomp : Fin.append (uncompactifyPi u) (uncompactifyPi v) =
            uncompactifyPi (Fin.append u v) := by
          ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp [uncompactifyPi_apply]
        rw [hcomp]; exact hmem.2
      · rintro ⟨hu, y, hy⟩
        refine ⟨compactifyPi y, openHalfCube_subset_unitCube m (compactifyPi_mem_openHalfCube y),
          ?_⟩
        refine ⟨mem_openHalfCube_iff.mpr fun j ↦ Fin.addCases
          (fun i ↦ by simpa using mem_openHalfCube_iff.mp hu i)
          (fun j ↦ by simpa [compactifyPi_apply] using compactify_mem_Ioo (y j)) j, ?_⟩
        have hcomp : uncompactifyPi (Fin.append u (compactifyPi y)) =
            Fin.append (uncompactifyPi u) y := by
          ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
            simp [uncompactifyPi_apply, compactifyPi_apply, uncompactify_compactify]
        rwa [hcomp]
    exact hProj.to_isQAParametrizable hC hdiv
  · intro hP
    refine (IsExistentialDefinableIn.preimage_compactifyPi hP.isExistentialDefinableIn).of_eq ?_
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ compactifyPi_injective n hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- For subsets `T ⊆ openHalfCube n`, existential definability in
`restrictedQuasianalyticFamily C` coincides with `IsQAParametrizable C T`. -/
theorem isExistentialDefinableIn_iff_isQAParametrizable_of_subset (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n : ℕ} {T : Set (Fin n → ℝ)}
    (hsub : T ⊆ openHalfCube n) :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C) T ↔ IsQAParametrizable C T := by
  refine ⟨fun hT ↦ ?_, fun hP ↦ hP.isExistentialDefinableIn⟩
  have hEq : compactifyPi '' (compactifyPi ⁻¹' T) = T := by
    ext u
    exact ⟨fun ⟨_, hx, hxu⟩ ↦ hxu ▸ hx,
      fun hu ↦ ⟨uncompactifyPi u, by simpa [compactifyPi_uncompactifyPi (hsub hu)] using hu,
        compactifyPi_uncompactifyPi (hsub hu)⟩⟩
  rw [← hEq]
  exact (hC.isExistentialDefinableIn_iff_isQAParametrizable hdiv).mp
    (IsExistentialDefinableIn.preimage_compactifyPi hT)

end IsQuasianalyticClass

end Real
