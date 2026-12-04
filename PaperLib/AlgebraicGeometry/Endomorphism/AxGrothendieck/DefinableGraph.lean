module

public import Mathlib.FieldTheory.AxGrothendieck

import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Definable-Graph Ax–Grothendieck Transfer over Algebraically Closed Fields

This module proves a first-order definable-graph version of the Ax–Grothendieck theorem over
algebraically closed fields using the completeness of `Theory.ACF` and Frobenius-fixed finite
subfields in positive characteristic (`ax_grothendieck_of_definable_graph`), together with the
definable chart-stratum and polynomial transition-relation predicates (`chartStratumAt`,
`chartRelPair`, `definable_chartRelPair`) used to reduce the scheme-theoretic Ax–Grothendieck
theorem over algebraically closed fields to first-order definable graphs.

## Main declarations

- `AlgebraicGeometry.ax_grothendieck_of_definable_graph`
- `AlgebraicGeometry.chartStratumAt`, `AlgebraicGeometry.chartRelPair`
- `AlgebraicGeometry.definable_chartRelPair`
-/

public noncomputable section

universe u

namespace AlgebraicGeometry

open FirstOrder Language FirstOrder.Field FirstOrder.Ring BoundedFormula

private def definableGraphSurjSentence {α ι : Type*} [Finite α] [Finite ι]
    (ψ : Language.ring.Formula (α ⊕ (ι ⊕ ι))) : Language.ring.Sentence :=
  let eqPair : Language.ring.Formula (α ⊕ (ι ⊕ (ι ⊕ ι))) :=
    Formula.iInf fun i : ι ↦ Term.equal
      (Term.var (Sum.inr (Sum.inr (Sum.inl i)))) (Term.var (Sum.inr (Sum.inr (Sum.inr i))))
  let maps : Language.ring.Formula α :=
    Formula.iAlls (ι ⊕ ι) <| Formula.imp ψ <| Formula.iExs ι <|
      ψ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inr) Sum.inr))
  let singleVal : Language.ring.Formula α :=
    Formula.iAlls (ι ⊕ (ι ⊕ ι)) <|
      Formula.imp (ψ.relabel (Sum.map id (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)))) <|
        Formula.imp (ψ.relabel (Sum.map id (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))) eqPair
  let inj : Language.ring.Formula α :=
    Formula.iAlls (ι ⊕ (ι ⊕ ι)) <|
      Formula.imp (ψ.relabel (Sum.map id (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl))) <|
        Formula.imp (ψ.relabel (Sum.map id (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl))) eqPair
  let surj : Language.ring.Formula α :=
    Formula.iAlls (ι ⊕ ι) <| Formula.imp ψ <| Formula.iExs ι <|
      ψ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inl)))
  Formula.iAlls α ((maps.imp (singleVal.imp (inj.imp surj))).relabel Sum.inr)

private lemma realize_definableGraphSurjSentence {K α ι : Type*} [Field K] [CompatibleRing K]
    [Finite α] [Finite ι] (ψ : Language.ring.Formula (α ⊕ (ι ⊕ ι))) :
    (K ⊨ definableGraphSurjSentence ψ) ↔
      ∀ v : α → K,
        (∀ x y : ι → K, ψ.Realize (Sum.elim v (Sum.elim x y)) →
          ∃ z : ι → K, ψ.Realize (Sum.elim v (Sum.elim y z))) →
        (∀ x y₁ y₂ : ι → K, ψ.Realize (Sum.elim v (Sum.elim x y₁)) →
          ψ.Realize (Sum.elim v (Sum.elim x y₂)) → y₁ = y₂) →
        (∀ x₁ x₂ y : ι → K, ψ.Realize (Sum.elim v (Sum.elim x₁ y)) →
          ψ.Realize (Sum.elim v (Sum.elim x₂ y)) → x₁ = x₂) →
        ∀ y z : ι → K, ψ.Realize (Sum.elim v (Sum.elim y z)) →
          ∃ x : ι → K, ψ.Realize (Sum.elim v (Sum.elim x y)) := by
  have h1 (v : α → K) (u : ι ⊕ ι → K) (z : ι → K) :
      (fun a ↦ Sum.elim (Sum.elim v u) z a) ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inr) Sum.inr) =
      Sum.elim v (Sum.elim (u ∘ Sum.inr) z) := by ext (_ | (_ | _)) <;> rfl
  have h2 (v : α → K) (u : ι ⊕ ι → K) (x : ι → K) :
      (fun a ↦ Sum.elim (Sum.elim v u) x a) ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inl)) =
      Sum.elim v (Sum.elim x (u ∘ Sum.inl)) := by ext (_ | (_ | _)) <;> rfl
  simp only [definableGraphSurjSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_equal, Term.realize_var, Sum.elim_comp_inr, Sum.elim_inr, h1, h2]
  refine forall_congr' fun v ↦ imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_))
  · exact ⟨fun h x y hxy ↦ h (Sum.elim x y) hxy,
      fun h u hu ↦ h (u ∘ Sum.inl) (u ∘ Sum.inr) (by simpa)⟩
  · exact ⟨fun h x y₁ y₂ h₁ h₂ ↦ funext <| h (Sum.elim x (Sum.elim y₁ y₂))
        (by convert h₁ using 2; ext (_ | (_ | _)) <;> rfl)
        (by convert h₂ using 2; ext (_ | (_ | _)) <;> rfl),
      fun h u h₁ h₂ i ↦ congr_fun (h (u ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr)
        (by convert h₁ using 2; ext (_ | (_ | _)) <;> rfl)
        (by convert h₂ using 2; ext (_ | (_ | _)) <;> rfl)) i⟩
  · exact ⟨fun h x₁ x₂ y h₁ h₂ ↦ funext <| h (Sum.elim y (Sum.elim x₁ x₂))
        (by convert h₁ using 2; ext (_ | (_ | _)) <;> rfl)
        (by convert h₂ using 2; ext (_ | (_ | _)) <;> rfl),
      fun h u h₁ h₂ i ↦ congr_fun (h (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr) (u ∘ Sum.inl)
        (by convert h₁ using 2; ext (_ | (_ | _)) <;> rfl)
        (by convert h₂ using 2; ext (_ | (_ | _)) <;> rfl)) i⟩
  · exact ⟨fun h y z hyz ↦ h (Sum.elim y z) hyz,
      fun h u hu ↦ h (u ∘ Sum.inl) (u ∘ Sum.inr) (by simpa)⟩

private lemma ACF_models_definableGraphSurjSentence_of_prime {α ι : Type*} [Finite α]
    [Finite ι] {p : ℕ} (hp : p.Prime) (ψ : Language.ring.Formula (α ⊕ (ι ⊕ ι))) :
    Theory.ACF p ⊨ᵇ definableGraphSurjSentence ψ := by
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p); let _ := compatibleRingOfRing L
  rw [← (ACF_isComplete (Or.inl hp)).realize_sentence_iff _ L, realize_definableGraphSurjSentence]
  intro v hmaps hfun hinj y₀ z₀ hy₀
  classical
  cases nonempty_fintype α; cases nonempty_fintype ι
  let s : Finset L := Finset.univ.image v ∪ Finset.univ.image y₀
  let E : IntermediateField (ZMod p) L := IntermediateField.adjoin (ZMod p) (s : Set L)
  have : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have : Finite E := Module.finite_of_finite (ZMod p)
  let r : ℕ := Module.finrank (ZMod p) E
  have hE_eq : E.toSubfield = TauCeti.frobeniusFixedSubfield L p r :=
    TauCeti.eq_frobeniusFixedSubfield_of_natCard L p r <|
      (Nat.card_congr (Equiv.subtypeEquivRight (E.mem_toSubfield ·))).trans
        (FiniteField.pow_finrank_eq_natCard p E).symm
  let σ_alg : L ≃ₐ[ZMod p] L := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ^ r
  have hσ_fix (z : L) : σ_alg z = z ↔ z ∈ E := by
    have h1 : σ_alg z = z ^ p ^ r := by
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]; simp [ZMod.card]
    rw [h1, ← TauCeti.mem_frobeniusFixedSubfield, ← hE_eq, E.mem_toSubfield]
  let σ : L ≃[Language.ring] L := languageEquivEquivRingEquiv.symm σ_alg.toRingEquiv
  have hv_fix (a : α) : σ (v a) = v a :=
    (hσ_fix (v a)).mpr <| IntermediateField.subset_adjoin (ZMod p) (s : Set L)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hy₀_mem (i : ι) : y₀ i ∈ E :=
    IntermediateField.subset_adjoin (ZMod p) (s : Set L)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let S_E : Set (ι → E) :=
    {x | ∃ y : ι → L, ψ.Realize (Sum.elim v (Sum.elim (fun i ↦ (x i : L)) y))}
  have hstep : ∀ x : S_E, ∃ y : S_E,
      ψ.Realize (Sum.elim v (Sum.elim (fun i ↦ (x.1 i : L)) (fun i ↦ (y.1 i : L)))) := by
    rintro ⟨x, y, hyψ⟩
    have hψ_σ : ψ.Realize (Sum.elim v (Sum.elim (fun i ↦ (x i : L)) (σ ∘ y))) := by
      have hcomp : σ ∘ Sum.elim v (Sum.elim (fun i ↦ (x i : L)) y) =
          Sum.elim v (Sum.elim (fun i ↦ (x i : L)) (σ ∘ y)) := by
        ext (a | (i | i)) <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
        · exact hv_fix a
        · exact (hσ_fix (x i : L)).mpr (x i).2
      rw [← hcomp]; exact (StrongHomClass.realize_formula σ ψ).mpr hyψ
    have hy_eq : σ ∘ y = y := hfun _ _ _ hψ_σ hyψ
    exact ⟨⟨fun i ↦ ⟨y i, (hσ_fix (y i)).mp (congr_fun hy_eq i)⟩, hmaps _ _ hyψ⟩, hyψ⟩
  choose g hg using hstep
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp fun x₁ x₂ h ↦ by
    have h1 := hg x₁; rw [h] at h1; ext i; exact congr_fun (hinj _ _ _ h1 (hg x₂)) i
  obtain ⟨⟨x, hx⟩, hxg⟩ := hg_surj ⟨fun i ↦ ⟨y₀ i, hy₀_mem i⟩, z₀, hy₀⟩
  have hy_eq : (fun i ↦ (((g ⟨x, hx⟩).1 i : E) : L)) = y₀ :=
    funext fun i ↦ congrArg Subtype.val (congr_fun (congrArg Subtype.val hxg) i)
  have hreal := hg ⟨x, hx⟩
  exact ⟨fun i ↦ (x i : L), by rwa [hy_eq] at hreal⟩

/-- **Definable-graph Ax–Grothendieck theorem**: over an algebraically closed field $K$, any
first-order definable relation $R \subseteq K^\iota \times K^\iota$ (with $\iota$ finite) that is
the graph of an injective self-map of its domain is automatically surjective onto its domain. -/
theorem ax_grothendieck_of_definable_graph {K ι : Type*} [Field K] [IsAlgClosed K]
    [Finite ι] [CompatibleRing K]
    (R : Set ((ι ⊕ ι) → K)) (hR : (Set.univ : Set K).Definable Language.ring R)
    (hmaps : ∀ x y : ι → K, Sum.elim x y ∈ R → ∃ z : ι → K, Sum.elim y z ∈ R)
    (hfun : ∀ x y₁ y₂ : ι → K, Sum.elim x y₁ ∈ R → Sum.elim x y₂ ∈ R → y₁ = y₂)
    (hinj : ∀ x₁ x₂ y : ι → K, Sum.elim x₁ y ∈ R → Sum.elim x₂ y ∈ R → x₁ = x₂) :
    ∀ y z : ι → K, Sum.elim y z ∈ R → ∃ x : ι → K, Sum.elim x y ∈ R := by
  classical
  obtain ⟨A₀, -, hR₀⟩ := Set.definable_iff_finitely_definable.mp hR
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hR₀
  have hp : (ringChar K).Prime ∨ ringChar K = 0 := CharP.char_is_prime_or_zero K (ringChar K)
  have hmod : Theory.ACF (ringChar K) ⊨ᵇ definableGraphSurjSentence ψ := by
    rcases hp with hp_prime | hp0
    · exact ACF_models_definableGraphSurjSentence_of_prime hp_prime ψ
    · rw [hp0, ACF_zero_realize_iff_infinite_ACF_prime_realize]
      convert Set.infinite_univ (α := Nat.Primes) using 1; rw [Set.eq_univ_iff_forall]
      exact fun ⟨q, hq⟩ ↦ ACF_models_definableGraphSurjSentence_of_prime hq ψ
  rw [← (ACF_isComplete hp).realize_sentence_iff _ K, realize_definableGraphSurjSentence] at hmod
  have hR_mem (x y : ι → K) :
      Sum.elim x y ∈ R ↔ ψ.Realize (Sum.elim (Subtype.val : A₀ → K) (Sum.elim x y)) := by
    rw [hψ]; rfl
  intro y z hyz
  obtain ⟨x, hxy⟩ := hmod Subtype.val
    (fun x y h ↦ by
      obtain ⟨z', hz'⟩ := hmaps x y ((hR_mem x y).mpr h)
      exact ⟨z', (hR_mem y z').mp hz'⟩)
    (fun x y₁ y₂ h₁ h₂ ↦ hfun x y₁ y₂ ((hR_mem x y₁).mpr h₁) ((hR_mem x y₂).mpr h₂))
    (fun x₁ x₂ y' h₁ h₂ ↦ hinj x₁ x₂ y' ((hR_mem x₁ y').mpr h₁) ((hR_mem x₂ y').mpr h₂))
    y z ((hR_mem y z).mp hyz)
  exact ⟨x, (hR_mem x y).mpr hxy⟩

private lemma definable_of_mvPoly {k γ : Type*} [Field k] [CompatibleRing k]
    (Q : MvPolynomial γ k) :
    (Set.univ : Set k).Definable Language.ring {w : γ → k | MvPolynomial.eval w Q = 0} := by
  convert (mvPolynomial_zeroLocus_definable ({Q} : Finset (MvPolynomial γ k))).mono
    (Set.subset_univ _) using 1
  rw [Finset.coe_singleton, MvPolynomial.zeroLocus_span]; ext w
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.forall_mem_singleton, MvPolynomial.aeval_eq_eval]

/-- Disjoint-cover coordinate stratum for chart index `c : Fin r`, cut out by chart-indicator
coordinates, vanishing of non-`c` coordinates, the ideal `I c`, and overlap polynomials `Pov c t`
for earlier charts `t < c`. -/
@[expose] def chartStratumAt {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)) {Nov : Fin r → Fin r → ℕ}
    (Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k)
    {γ : Type*} (emb : (Fin r ⊕ Σ j : Fin r, Fin (n j)) → γ) (c : Fin r) : Set (γ → k) :=
  {w | (∀ a : Fin r, w (emb (Sum.inl a)) = if a = c then 1 else 0) ∧
    (∀ p : Σ a : Fin r, Fin (n a), p.1 ≠ c → w (emb (Sum.inr p)) = 0) ∧
    (∀ P ∈ I c, MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) P = 0) ∧
    (∀ t : Fin r, t < c → ∀ ℓ : Fin (Nov c t),
      MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) (Pov c t ℓ) = 0)}

/-- Explicit unfolding equation for `AlgebraicGeometry.chartStratumAt`. -/
theorem chartStratumAt_def {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)) {Nov : Fin r → Fin r → ℕ}
    (Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k)
    {γ : Type*} (emb : (Fin r ⊕ Σ j : Fin r, Fin (n j)) → γ) (c : Fin r) :
    chartStratumAt I Pov emb c =
      {w | (∀ a : Fin r, w (emb (Sum.inl a)) = if a = c then 1 else 0) ∧
        (∀ p : Σ a : Fin r, Fin (n a), p.1 ≠ c → w (emb (Sum.inr p)) = 0) ∧
        (∀ P ∈ I c, MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) P = 0) ∧
        (∀ t : Fin r, t < c → ∀ ℓ : Fin (Nov c t),
          MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) (Pov c t ℓ) = 0)} :=
  rfl

/-- Membership characterization for `chartStratumAt`. -/
@[grind =] theorem mem_chartStratumAt {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    {I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)} {Nov : Fin r → Fin r → ℕ}
    {Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k}
    {γ : Type*} {emb : (Fin r ⊕ Σ j : Fin r, Fin (n j)) → γ} {c : Fin r} {w : γ → k} :
    w ∈ chartStratumAt I Pov emb c ↔
      (∀ a : Fin r, w (emb (Sum.inl a)) = if a = c then 1 else 0) ∧
      (∀ p : Σ a : Fin r, Fin (n a), p.1 ≠ c → w (emb (Sum.inr p)) = 0) ∧
      (∀ P ∈ I c, MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) P = 0) ∧
      (∀ t : Fin r, t < c → ∀ ℓ : Fin (Nov c t),
        MvPolynomial.eval (fun m ↦ w (emb (Sum.inr ⟨c, m⟩))) (Pov c t ℓ) = 0) :=
  Iff.rfl

/-- Polynomial transition relation between chart stratum `i` and chart stratum `j` cut out by
denominators `Pd`, exponents `exptr`, and numerators `Pnum`. -/
@[expose] def chartRelPair {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)) {Nov : Fin r → Fin r → ℕ}
    (Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k) {Ntr : Fin r → Fin r → ℕ}
    (Pd : ∀ i j, Fin (Ntr i j) → MvPolynomial (Fin (n i)) k)
    (exptr : ∀ i j, Fin (Ntr i j) → Fin (n j) → ℕ)
    (Pnum : ∀ i j, Fin (Ntr i j) → Fin (n j) → MvPolynomial (Fin (n i)) k) (i j : Fin r) :
    Set (((Fin r ⊕ Σ a : Fin r, Fin (n a)) ⊕ (Fin r ⊕ Σ a : Fin r, Fin (n a))) → k) :=
  {u | u ∈ chartStratumAt I Pov Sum.inl i ∧ u ∈ chartStratumAt I Pov Sum.inr j ∧
    ∃ ℓ : Fin (Ntr i j),
      MvPolynomial.eval (fun m ↦ u (Sum.inl (Sum.inr ⟨i, m⟩))) (Pd i j ℓ) ≠ 0 ∧
      ∀ m : Fin (n j),
        u (Sum.inr (Sum.inr ⟨j, m⟩)) *
          MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pd i j ℓ) ^ exptr i j ℓ m =
        MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pnum i j ℓ m)}

/-- Explicit unfolding equation for `AlgebraicGeometry.chartRelPair`. -/
theorem chartRelPair_def {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)) {Nov : Fin r → Fin r → ℕ}
    (Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k) {Ntr : Fin r → Fin r → ℕ}
    (Pd : ∀ i j, Fin (Ntr i j) → MvPolynomial (Fin (n i)) k)
    (exptr : ∀ i j, Fin (Ntr i j) → Fin (n j) → ℕ)
    (Pnum : ∀ i j, Fin (Ntr i j) → Fin (n j) → MvPolynomial (Fin (n i)) k) (i j : Fin r) :
    chartRelPair I Pov Pd exptr Pnum i j =
      {u | u ∈ chartStratumAt I Pov Sum.inl i ∧ u ∈ chartStratumAt I Pov Sum.inr j ∧
        ∃ ℓ : Fin (Ntr i j),
          MvPolynomial.eval (fun m ↦ u (Sum.inl (Sum.inr ⟨i, m⟩))) (Pd i j ℓ) ≠ 0 ∧
          ∀ m : Fin (n j),
            u (Sum.inr (Sum.inr ⟨j, m⟩)) *
              MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pd i j ℓ) ^
                exptr i j ℓ m =
            MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pnum i j ℓ m)} :=
  rfl

/-- Membership characterization for `chartRelPair`. -/
@[grind =] theorem mem_chartRelPair {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    {I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)} {Nov : Fin r → Fin r → ℕ}
    {Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k} {Ntr : Fin r → Fin r → ℕ}
    {Pd : ∀ i j, Fin (Ntr i j) → MvPolynomial (Fin (n i)) k}
    {exptr : ∀ i j, Fin (Ntr i j) → Fin (n j) → ℕ}
    {Pnum : ∀ i j, Fin (Ntr i j) → Fin (n j) → MvPolynomial (Fin (n i)) k} {i j : Fin r}
    {u : ((Fin r ⊕ Σ a : Fin r, Fin (n a)) ⊕ (Fin r ⊕ Σ a : Fin r, Fin (n a))) → k} :
    u ∈ chartRelPair I Pov Pd exptr Pnum i j ↔
      u ∈ chartStratumAt I Pov Sum.inl i ∧ u ∈ chartStratumAt I Pov Sum.inr j ∧
      ∃ ℓ : Fin (Ntr i j),
        MvPolynomial.eval (fun m ↦ u (Sum.inl (Sum.inr ⟨i, m⟩))) (Pd i j ℓ) ≠ 0 ∧
        ∀ m : Fin (n j),
          u (Sum.inr (Sum.inr ⟨j, m⟩)) *
            MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pd i j ℓ) ^
              exptr i j ℓ m =
          MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pnum i j ℓ m) :=
  Iff.rfl

/-- Every polynomial chart transition relation `chartRelPair` is first-order definable over `k`
in the language of rings. -/
theorem definable_chartRelPair {k : Type u} [Field k] [CompatibleRing k] {r : ℕ}
    {n : Fin r → ℕ} (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) k)) {Nov : Fin r → Fin r → ℕ}
    (Pov : ∀ i t, Fin (Nov i t) → MvPolynomial (Fin (n i)) k) {Ntr : Fin r → Fin r → ℕ}
    (Pd : ∀ i j, Fin (Ntr i j) → MvPolynomial (Fin (n i)) k)
    (exptr : ∀ i j, Fin (Ntr i j) → Fin (n j) → ℕ)
    (Pnum : ∀ i j, Fin (Ntr i j) → Fin (n j) → MvPolynomial (Fin (n i)) k) (i j : Fin r) :
    (Set.univ : Set k).Definable Language.ring (chartRelPair I Pov Pd exptr Pnum i j) := by
  let ι := Fin r ⊕ Σ a : Fin r, Fin (n a)
  have hren (m : ℕ) (f : Fin m → ι ⊕ ι) (u : ι ⊕ ι → k) (P : MvPolynomial (Fin m) k) :
      MvPolynomial.eval u (MvPolynomial.rename f P) = MvPolynomial.eval (fun a ↦ u (f a)) P := by
    induction P using MvPolynomial.induction_on <;> simp [*]
  have hev (m : ℕ) (f : Fin m → ι ⊕ ι) (P : MvPolynomial (Fin m) k) :
      (Set.univ : Set k).Definable Language.ring
        {u : ι ⊕ ι → k | MvPolynomial.eval (fun a ↦ u (f a)) P = 0} := by
    convert definable_of_mvPoly (MvPolynomial.rename f P) using 1
    ext u; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hren]
  have hcoord (c : ι ⊕ ι) (v : k) :
      (Set.univ : Set k).Definable Language.ring {u : ι ⊕ ι → k | u c = v} := by
    convert definable_of_mvPoly (MvPolynomial.X c - MvPolynomial.C v : MvPolynomial (ι ⊕ ι) k)
      using 1
    ext u; simp [sub_eq_zero]
  have hfor (δ : Type) [Finite δ] {P : δ → (ι ⊕ ι → k) → Prop}
      (hP : ∀ d, (Set.univ : Set k).Definable Language.ring {u | P d u}) :
      (Set.univ : Set k).Definable Language.ring {u | ∀ d, P d u} := by
    convert Set.definable_iInter_of_finite hP using 1; ext; simp
  have himp (P : Prop) {q : (ι ⊕ ι → k) → Prop}
      (hq : (Set.univ : Set k).Definable Language.ring {u | q u}) :
      (Set.univ : Set k).Definable Language.ring {u | P → q u} := by
    by_cases hP : P
    · convert hq using 1; ext; simp [hP]
    · convert Set.definable_univ using 1; ext; simp [hP]
  have hstrat (emb : ι → ι ⊕ ι) (c : Fin r) :
      (Set.univ : Set k).Definable Language.ring (chartStratumAt I Pov emb c) := by
    obtain ⟨s, hs⟩ : (I c).FG := IsNoetherian.noetherian (I c)
    have hI : (Set.univ : Set k).Definable Language.ring
        {u : ι ⊕ ι → k |
          ∀ P ∈ I c, MvPolynomial.eval (fun m ↦ u (emb (Sum.inr ⟨c, m⟩))) P = 0} := by
      rw [← hs]
      convert Set.definable_iInter_of_finite (fun Q : s ↦
        hev (n c) (fun m ↦ emb (Sum.inr ⟨c, m⟩)) Q.1) using 1
      ext u; rw [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h ⟨Q, hQ⟩ ↦ h Q (Ideal.subset_span hQ), fun h P hP ↦ ?_⟩
      exact (Ideal.span_le.mpr fun Q hQ ↦ h ⟨Q, hQ⟩ :
        Ideal.span (s : Set _) ≤ RingHom.ker (MvPolynomial.eval _)) hP
    exact (hfor (Fin r) fun a ↦ hcoord (emb (Sum.inl a)) _).inter <|
      (hfor (Σ a : Fin r, Fin (n a)) fun p ↦ himp (p.1 ≠ c) (hcoord (emb (Sum.inr p)) 0)).inter <|
        hI.inter (hfor (Fin r) fun t ↦ himp (t < c)
          (hfor (Fin (Nov c t)) fun ℓ ↦ hev (n c) (fun m ↦ emb (Sum.inr ⟨c, m⟩)) (Pov c t ℓ)))
  have hrel_eq (ℓ : Fin (Ntr i j)) (m : Fin (n j)) :
      (Set.univ : Set k).Definable Language.ring
        {u : ι ⊕ ι → k |
          u (Sum.inr (Sum.inr ⟨j, m⟩)) *
            MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pd i j ℓ) ^ exptr i j ℓ m =
          MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pnum i j ℓ m)} := by
    convert definable_of_mvPoly (MvPolynomial.X (Sum.inr (Sum.inr ⟨j, m⟩)) *
      MvPolynomial.rename (fun t ↦ (Sum.inl (Sum.inr ⟨i, t⟩) : ι ⊕ ι)) (Pd i j ℓ) ^
        exptr i j ℓ m -
      MvPolynomial.rename (fun t ↦ (Sum.inl (Sum.inr ⟨i, t⟩) : ι ⊕ ι)) (Pnum i j ℓ m)) using 1
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      hren, hren, sub_eq_zero]
  have hex : (Set.univ : Set k).Definable Language.ring
      {u : ι ⊕ ι → k | ∃ ℓ : Fin (Ntr i j),
        MvPolynomial.eval (fun m ↦ u (Sum.inl (Sum.inr ⟨i, m⟩))) (Pd i j ℓ) ≠ 0 ∧
        ∀ m : Fin (n j),
          u (Sum.inr (Sum.inr ⟨j, m⟩)) *
            MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pd i j ℓ) ^ exptr i j ℓ m =
          MvPolynomial.eval (fun t ↦ u (Sum.inl (Sum.inr ⟨i, t⟩))) (Pnum i j ℓ m)} := by
    convert Set.definable_iUnion_of_finite (fun ℓ : Fin (Ntr i j) ↦
      (hev (n i) (fun m ↦ Sum.inl (Sum.inr ⟨i, m⟩)) (Pd i j ℓ)).compl.inter <|
        hfor (Fin (n j)) fun m ↦ hrel_eq ℓ m) using 1
    ext u; simp
  exact (hstrat Sum.inl i).inter ((hstrat Sum.inr j).inter hex)

end AlgebraicGeometry
