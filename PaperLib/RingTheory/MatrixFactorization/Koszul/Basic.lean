module

public import PaperLib.RingTheory.MatrixFactorization.Basic

/-!
# Iterated Koszul Matrix Factorizations

This module constructs iterated Koszul matrix factorizations `koszulFactorization a b` of
dot-product potentials `koszulPotential a b = ∑ i : Fin n, a i * b i` over a commutative ring `S`,
and proves coordinate-ideal annihilation and unimodular contractibility in
`HMF(S, koszulPotential a b)`.

## Main declarations

* `MatrixFactorization.koszulBase`, `MatrixFactorization.koszulBase_X₀`,
  `MatrixFactorization.koszulBase_X₁`, `MatrixFactorization.koszulBase_d₀`,
  `MatrixFactorization.koszulBase_d₁`, `MatrixFactorization.homotopyAnnihilator_koszulBase`,
  `MatrixFactorization.not_id_koszulBase_mem_nullHomotopic`: the `n = 0` Koszul base factorization
  of potential `0`, its zero homotopy annihilator, and non-contractibility over any nontrivial ring.
* `MatrixFactorization.koszulPotential`, `MatrixFactorization.koszulPotential_zero`,
  `MatrixFactorization.koszulPotential_succ`, `MatrixFactorization.koszulPotential_eq_sum`:
  recursive Koszul dot-product potential and explicit sum formula.
* `MatrixFactorization.koszulFactorization`, `MatrixFactorization.koszulFactorization_zero`,
  `MatrixFactorization.koszulFactorization_succ`: iterated Koszul matrix factorization `K_n(a; b)`.
* `MatrixFactorization.apply_left_mem_homotopyAnnihilator_koszulFactorization`,
  `MatrixFactorization.apply_right_mem_homotopyAnnihilator_koszulFactorization`,
  `MatrixFactorization.span_range_le_homotopyAnnihilator_koszulFactorization`: annihilation by all
  Koszul coordinates.
* `MatrixFactorization.id_koszulFactorization_mem_nullHomotopic_of_span_eq_top`,
  `MatrixFactorization.isZero_koszulFactorization_of_span_eq_top`,
  `MatrixFactorization.id_koszulFactorization_two_three_int_mem_nullHomotopic`: unimodular
  contractibility, vanishing in `HMF`, and a concrete unimodular witness on `ℤ`.
-/

public section

universe u

namespace MatrixFactorization

open CategoryTheory CategoryTheory.Limits TauCeti.MatrixFactorization

/-! ### Iterated Koszul Matrix Factorizations -/

section KoszulFactorization

/-- The `n = 0` Koszul base factorization `(S --0--> 0 --0--> S)` of potential `0` over `S`,
serving as the tensor-product base object for iterated Koszul matrix factorizations. -/
@[expose] def koszulBase (S : Type u) [CommRing S] : TauCeti.MatrixFactorization S (0 : S) :=
  ofCurvedDuplex
    { X₀ := FGModuleCat.of S S
      X₁ := FGModuleCat.of S PUnit
      d₀ := 0
      d₁ := 0
      d₀_comp_d₁ := by simp
      d₁_comp_d₀ := by simp }
    (by infer_instance) (by infer_instance)

/-- The even component of `koszulBase S` is the rank-one free `S`-module `FGModuleCat.of S S`. -/
@[simp] theorem koszulBase_X₀ (S : Type u) [CommRing S] :
    (koszulBase S).obj.X₀ = FGModuleCat.of S S := rfl

/-- The odd component of `koszulBase S` is the zero `S`-module `FGModuleCat.of S PUnit`. -/
@[simp] theorem koszulBase_X₁ (S : Type u) [CommRing S] :
    (koszulBase S).obj.X₁ = FGModuleCat.of S PUnit := rfl

/-- The even-to-odd differential of `koszulBase S` is zero. -/
@[simp] theorem koszulBase_d₀ (S : Type u) [CommRing S] :
    (koszulBase S).obj.d₀ = 0 := rfl

/-- The odd-to-even differential of `koszulBase S` is zero. -/
@[simp] theorem koszulBase_d₁ (S : Type u) [CommRing S] :
    (koszulBase S).obj.d₁ = 0 := rfl

/-- The homotopy annihilator of the `n = 0` Koszul base factorization `koszulBase S` is the zero
ideal `⊥`. -/
@[simp] theorem homotopyAnnihilator_koszulBase (S : Type u) [CommRing S] :
    homotopyAnnihilator (koszulBase S) = ⊥ := by
  ext r
  rw [mem_homotopyAnnihilator_iff, mem_nullHomotopic_iff, Ideal.mem_bot]
  constructor
  · rintro ⟨h₀, h₁, hh⟩
    have h0 := congrArg TauCeti.CurvedDuplex.Hom.f₀ hh
    rw [TauCeti.CurvedDuplex.nullHomotopicMap_f₀, ObjectProperty.smul_hom,
      ObjectProperty.FullSubcategory.id_hom, TauCeti.CurvedDuplex.smul_f₀,
      TauCeti.CurvedDuplex.id_f₀, koszulBase_d₀, koszulBase_d₁, zero_comp, comp_zero, add_zero]
      at h0
    have hval := congrArg (fun k : (koszulBase S).obj.X₀ ⟶ (koszulBase S).obj.X₀ ↦
      k.hom.hom (1 : S)) h0
    change (0 : S) = r * 1 at hval
    simpa using hval.symm
  · rintro rfl
    exact ⟨0, 0, by ext <;> simp⟩

/-- Non-tautology witness: over any nontrivial commutative ring `S`, the identity morphism of
`koszulBase S` is not null-homotopic. -/
theorem not_id_koszulBase_mem_nullHomotopic (S : Type u) [CommRing S] [Nontrivial S] :
    𝟙 (koszulBase S) ∉ (nullHomotopic (S := S) (w := 0)).hom _ _ := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_koszulBase]
  exact bot_ne_top

variable {S : Type u} [CommRing S]

/-- The **Koszul dot-product potential** `w_n(a, b)` of two `n`-tuples `a, b : Fin n → S`, defined
recursively by `0` at `n = 0` and `w_m(init a, init b) + a_m * b_m` at `n = m + 1`. -/
@[expose] def koszulPotential : ∀ {n : ℕ}, (Fin n → S) → (Fin n → S) → S
  | 0, _, _ => 0
  | _ + 1, a, b => koszulPotential (Fin.init a) (Fin.init b) + a (Fin.last _) * b (Fin.last _)

/-- Base step for `koszulPotential`: the empty dot product at `n = 0` equals `0`. -/
@[simp] theorem koszulPotential_zero (a b : Fin 0 → S) : koszulPotential a b = 0 := rfl

/-- Recursive step for `koszulPotential` at length `m + 1`. -/
@[simp] theorem koszulPotential_succ {m : ℕ} (a b : Fin (m + 1) → S) :
    koszulPotential a b =
      koszulPotential (Fin.init a) (Fin.init b) + a (Fin.last m) * b (Fin.last m) := rfl

/-- The **iterated Koszul matrix factorization** `K_n(a; b)` of `koszulPotential a b`, built from
`koszulBase S` at `n = 0` by successively tensoring on the right with `rankOne (a_m) (b_m) rfl`. -/
@[expose] noncomputable def koszulFactorization :
    ∀ {n : ℕ} (a b : Fin n → S), TauCeti.MatrixFactorization S (koszulPotential a b)
  | 0, _, _ => koszulBase S
  | m + 1, a, b =>
      tensorObj (koszulFactorization (Fin.init a) (Fin.init b))
        (rankOne (a (Fin.last m)) (b (Fin.last m)) rfl)

/-- Base step for `koszulFactorization`: at `n = 0`, `koszulFactorization a b = koszulBase S`. -/
@[simp] theorem koszulFactorization_zero (a b : Fin 0 → S) :
    koszulFactorization a b = koszulBase S := rfl

/-- Recursive step for `koszulFactorization` at length `m + 1`. -/
@[simp] theorem koszulFactorization_succ {m : ℕ} (a b : Fin (m + 1) → S) :
    koszulFactorization a b =
      tensorObj (koszulFactorization (Fin.init a) (Fin.init b))
        (rankOne (a (Fin.last m)) (b (Fin.last m)) rfl) := rfl

/-- The recursively defined Koszul potential equals the dot product `∑ i : Fin n, a i * b i`. -/
theorem koszulPotential_eq_sum {n : ℕ} (a b : Fin n → S) :
    koszulPotential a b = ∑ i : Fin n, a i * b i := by
  induction n with
  | zero => simp
  | succ m ih => rw [koszulPotential_succ, ih, Fin.sum_univ_castSucc]; rfl

/-- Every left coordinate `a i` annihilates `koszulFactorization a b` in `HMF(S, w_n(a, b))`. -/
theorem apply_left_mem_homotopyAnnihilator_koszulFactorization {n : ℕ}
    (a b : Fin n → S) (i : Fin n) :
    a i ∈ homotopyAnnihilator (koszulFactorization a b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [koszulFactorization_succ]
    refine homotopyAnnihilator_sup_le_tensorObj _ _ (Fin.lastCases ?_ (fun j ↦ ?_) i)
    · rw [homotopyAnnihilator_rankOne (S := S)]
      exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
    · simpa [Fin.init] using Ideal.mem_sup_left (ih (Fin.init a) (Fin.init b) j)

/-- Every right coordinate `b i` annihilates `koszulFactorization a b` in `HMF(S, w_n(a, b))`. -/
theorem apply_right_mem_homotopyAnnihilator_koszulFactorization {n : ℕ}
    (a b : Fin n → S) (i : Fin n) :
    b i ∈ homotopyAnnihilator (koszulFactorization a b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [koszulFactorization_succ]
    refine homotopyAnnihilator_sup_le_tensorObj _ _ (Fin.lastCases ?_ (fun j ↦ ?_) i)
    · rw [homotopyAnnihilator_rankOne (S := S)]
      exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
    · simpa [Fin.init] using Ideal.mem_sup_left (ih (Fin.init a) (Fin.init b) j)

/-- The ideal generated by all coordinates `a_0, ..., a_{n-1}, b_0, ..., b_{n-1}` is contained in
the homotopy annihilator of `koszulFactorization a b`. -/
theorem span_range_le_homotopyAnnihilator_koszulFactorization {n : ℕ} (a b : Fin n → S) :
    Ideal.span (Set.range a ∪ Set.range b) ≤ homotopyAnnihilator (koszulFactorization a b) := by
  rw [Ideal.span_le]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact apply_left_mem_homotopyAnnihilator_koszulFactorization a b i
  · exact apply_right_mem_homotopyAnnihilator_koszulFactorization a b i

/-- **Unimodular contractibility of Koszul factorizations**: if the coordinates of `a` and `b`
generate the unit ideal, then `koszulFactorization a b` has null-homotopic identity morphism. -/
theorem id_koszulFactorization_mem_nullHomotopic_of_span_eq_top {n : ℕ} (a b : Fin n → S)
    (h : Ideal.span (Set.range a ∪ Set.range b) = ⊤) :
    𝟙 (koszulFactorization a b) ∈
      (nullHomotopic (S := S) (w := koszulPotential a b)).hom _ _ := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, ← top_le_iff, ← h]
  exact span_range_le_homotopyAnnihilator_koszulFactorization a b

/-- If the coordinates of `a` and `b` generate the unit ideal, then `koszulFactorization a b`
becomes a zero object in `HMF(S, koszulPotential a b)`. -/
theorem isZero_koszulFactorization_of_span_eq_top {n : ℕ} (a b : Fin n → S)
    (h : Ideal.span (Set.range a ∪ Set.range b) = ⊤) :
    IsZero ((nullHomotopic (S := S) (w := koszulPotential a b)).quotientFunctor.obj
      (koszulFactorization a b)) :=
  (TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_koszulFactorization_mem_nullHomotopic_of_span_eq_top a b h)

/-- Positive unimodular witness over `ℤ`: for `n = 2`, `a = ![2, 3]`, and `b = ![1, 1]`, the
iterated Koszul matrix factorization `koszulFactorization a b` is contractible. -/
theorem id_koszulFactorization_two_three_int_mem_nullHomotopic :
    𝟙 (koszulFactorization (![2, 3] : Fin 2 → ℤ) (![1, 1] : Fin 2 → ℤ)) ∈
      (nullHomotopic (S := ℤ)
        (w := koszulPotential (![2, 3] : Fin 2 → ℤ) (![1, 1] : Fin 2 → ℤ))).hom _ _ := by
  refine id_koszulFactorization_mem_nullHomotopic_of_span_eq_top _ _ ?_
  rw [Ideal.eq_top_iff_one]
  have h2 : (2 : ℤ) ∈ Ideal.span (Set.range (![2, 3] : Fin 2 → ℤ) ∪
      Set.range (![1, 1] : Fin 2 → ℤ)) :=
    Ideal.subset_span (Or.inl ⟨0, rfl⟩)
  have h3 : (3 : ℤ) ∈ Ideal.span (Set.range (![2, 3] : Fin 2 → ℤ) ∪
      Set.range (![1, 1] : Fin 2 → ℤ)) :=
    Ideal.subset_span (Or.inl ⟨1, rfl⟩)
  simpa using sub_mem h3 h2

end KoszulFactorization

end MatrixFactorization
