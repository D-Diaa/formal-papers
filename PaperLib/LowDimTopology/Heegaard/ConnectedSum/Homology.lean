module

public import PaperLib.LowDimTopology.Heegaard.ConnectedSum.Basic
public import PaperLib.KnotTheory.FloerHomology.HeegaardAlexander

import PaperLib.LowDimTopology.Heegaard.ConnectedSum.DisjointSum

/-!
# Connected-Sum Properties, Basepoint-Avoiding Hat Homology Equivalence, and Witnesses

This module establishes the pullback and descent properties for domains, periodic domains, weak
admissibility, niceness, Euler measure, combinatorial Maslov index, hat domains, hat chain
complexes, and hat Heegaard Floer homology over `ZMod 2` on pointed connected sums
`H₁.connectedSum H₂ z₁ z₂`, together with nontriviality, multi-basepoint admissibility/niceness,
negative niceness, and lens-space evaluation witnesses.

## Main declarations

- `TauCeti.HeegaardRegionSystem.descendConnectedSumDomain`,
  `TauCeti.HeegaardRegionSystem.forall_basepoint_connectedSum_eq_zero_iff`,
  `TauCeti.HeegaardRegionSystem.connectedSumEquivDisjointSumGen`,
  `TauCeti.HeegaardRegionSystem.isDomainBetween_connectedSum_iff`,
  `TauCeti.HeegaardRegionSystem.mem_periodicDomains_connectedSum_iff`,
  `TauCeti.HeegaardRegionSystem.periodicDomainsConnectedSumEquiv`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_connectedSum_iff`: descent of basepoint-vanishing
  domains and identification of connecting domains, periodic domains, and weak admissibility on
  `H₁.connectedSum H₂ z₁ z₂` with those on `H₁.disjointSum H₂`.
- `TauCeti.HeegaardRegionSystem.cornerCount_connectedSum_inl_of_ne`,
  `TauCeti.HeegaardRegionSystem.cornerCount_connectedSum_inr_of_ne`,
  `TauCeti.HeegaardRegionSystem.isNice_connectedSum_iff`,
  `TauCeti.HeegaardRegionSystem.eulerMeasure_connectedSum_of_basepoint_eq_zero`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_connectedSum_of_basepoint_eq_zero`: niceness
  equivalence and equality of Euler measure and Maslov index for basepoint-vanishing domains on
  pointed connected sums.
- `TauCeti.HeegaardRegionSystem.hatDomainsConnectedSumEquiv`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_connectedSum_eq_disjointSum`,
  `TauCeti.HeegaardRegionSystem.connectedSumChainEquivDisjointSum`,
  `TauCeti.HeegaardRegionSystem.connectedSumChainEquivDisjointSum_hatDifferential`,
  `TauCeti.HeegaardRegionSystem.connectedSumHatHomologyEquivDisjointSum`: basepoint-avoiding
  hat-domain, hat-coefficient, chain-complex, and hat-homology equivalences between pointed
  connected sums and disjoint sums.
- `TauCeti.HeegaardRegionSystem.instNontrivialConnectedSumRegion`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_and_isNice_circleTimesSphere_connectedSum`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_and_isNice_doublyPointed_trefoil_connectedSum`,
  `TauCeti.HeegaardRegionSystem.not_isNice_trefoil_connectedSum_circleTimesSphere`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_lensSpace_connectedSum_of_disjointSum`:
  nontriviality, multi-basepoint admissibility/niceness witnesses, and lens-space evaluations.
-/

@[expose] public section

namespace TauCeti.HeegaardRegionSystem

/-! ### Connected-sum niceness, admissibility, and basepoint-avoiding chain isomorphism -/

section ConnectedSumProperties

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)

/-- Descend a domain on `Region₁ ⊕ Region₂` vanishing at `H₁.basepoint z₁` and `H₂.basepoint z₂`
to `H₁.ConnectedSumRegion H₂ z₁ z₂`. -/
def descendConnectedSumDomain {z₁ : Basepoint₁} {z₂ : Basepoint₂} (D : Region₁ ⊕ Region₂ → ℤ)
    (h₁ : D (Sum.inl (H₁.basepoint z₁)) = 0) (h₂ : D (Sum.inr (H₂.basepoint z₂)) = 0) :
    H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ :=
  Quotient.lift D (by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h₁.trans h₂.symm
    · exact h₂.trans h₁.symm)

/-- Pulling back `descendConnectedSumDomain D h₁ h₂` along `connectedSumRegionMk` recovers `D`. -/
@[simp] theorem descendConnectedSumDomain_comp_mk {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    (D : Region₁ ⊕ Region₂ → ℤ) (h₁ : D (Sum.inl (H₁.basepoint z₁)) = 0)
    (h₂ : D (Sum.inr (H₂.basepoint z₂)) = 0) :
    H₁.descendConnectedSumDomain H₂ D h₁ h₂ ∘ H₁.connectedSumRegionMk H₂ z₁ z₂ = D := rfl

section WithNonempty

variable [Nonempty Point₁] [Nonempty Point₂]

/-- A domain on `H₁.ConnectedSumRegion H₂ z₁ z₂` vanishes on all basepoints of
`H₁.connectedSum H₂ z₁ z₂` if and only if its pullback along `connectedSumRegionMk` vanishes on
all basepoints of `H₁.disjointSum H₂`. -/
theorem forall_basepoint_connectedSum_eq_zero_iff (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) :
    (∀ w : ConnectedSumBasepoint z₁ z₂, D ((H₁.connectedSum H₂ z₁ z₂).basepoint w) = 0) ↔
      ∀ b : Basepoint₁ ⊕ Basepoint₂,
        (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) ((H₁.disjointSum H₂).basepoint b) = 0 :=
  Quotient.forall

/-- Definitional identification of generators of `H₁.connectedSum H₂ z₁ z₂` with generators of
`H₁.disjointSum H₂`. -/
def connectedSumEquivDisjointSumGen (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    (H₁.connectedSum H₂ z₁ z₂).Generator ≃ (H₁.disjointSum H₂).Generator := Equiv.refl _

private theorem arcBoundary_connectedSum_eq (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) :
    (H₁.connectedSum H₂ z₁ z₂).alphaArcBoundary ((H₁.connectedSum H₂ z₁ z₂).alphaBoundary D) =
      (H₁.disjointSum H₂).alphaArcBoundary
        ((H₁.disjointSum H₂).alphaBoundary (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂)) ∧
    (H₁.connectedSum H₂ z₁ z₂).betaArcBoundary ((H₁.connectedSum H₂ z₁ z₂).betaBoundary D) =
      (H₁.disjointSum H₂).betaArcBoundary
        ((H₁.disjointSum H₂).betaBoundary (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂)) :=
  ⟨funext fun _ ↦ by simp only [alphaArcBoundary_apply, alphaBoundary_apply]; rfl,
   funext fun _ ↦ by simp only [betaArcBoundary_apply, betaBoundary_apply]; rfl⟩

/-- Pullback along `connectedSumRegionMk` identifies connecting domains on
`H₁.connectedSum H₂ z₁ z₂` with connecting domains on `H₁.disjointSum H₂`. -/
@[grind =] theorem isDomainBetween_connectedSum_iff (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (g h : (H₁.connectedSum H₂ z₁ z₂).Generator) (D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) :
    (H₁.connectedSum H₂ z₁ z₂).IsDomainBetween g h D ↔
      (H₁.disjointSum H₂).IsDomainBetween (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h)
        (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) := by
  obtain ⟨hα, hβ⟩ := H₁.arcBoundary_connectedSum_eq H₂ z₁ z₂ D
  rw [isDomainBetween_iff, isDomainBetween_iff, hα, hβ]; rfl

/-- Membership characterization of `periodicDomains` on `H₁.connectedSum H₂ z₁ z₂` via pullback
to `H₁.disjointSum H₂`. -/
@[grind =] theorem mem_periodicDomains_connectedSum_iff (z₁ : Basepoint₁)
    (z₂ : Basepoint₂) (P : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) :
    P ∈ (H₁.connectedSum H₂ z₁ z₂).periodicDomains ↔
      P ∘ H₁.connectedSumRegionMk H₂ z₁ z₂ ∈ (H₁.disjointSum H₂).periodicDomains := by
  obtain ⟨hα, hβ⟩ := H₁.arcBoundary_connectedSum_eq H₂ z₁ z₂ P
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff,
    H₁.forall_basepoint_connectedSum_eq_zero_iff H₂ z₁ z₂ P, hα, hβ]

/-- Additive isomorphism identifying periodic domains of `H₁.connectedSum H₂ z₁ z₂` with periodic
domains of `H₁.disjointSum H₂` via pullback along `connectedSumRegionMk`. -/
def periodicDomainsConnectedSumEquiv (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    (H₁.connectedSum H₂ z₁ z₂).periodicDomains ≃+ (H₁.disjointSum H₂).periodicDomains where
  toFun P := ⟨P.1 ∘ H₁.connectedSumRegionMk H₂ z₁ z₂,
    (H₁.mem_periodicDomains_connectedSum_iff H₂ z₁ z₂ P.1).mp P.2⟩
  map_add' _ _ := rfl
  invFun Q := ⟨H₁.descendConnectedSumDomain H₂ Q.1
      ((mem_periodicDomains_iff.mp Q.2).1 (Sum.inl z₁))
      ((mem_periodicDomains_iff.mp Q.2).1 (Sum.inr z₂)),
    (H₁.mem_periodicDomains_connectedSum_iff H₂ z₁ z₂ _).mpr Q.2⟩
  left_inv P := by cases P; ext q; exact Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Coercion of `periodicDomainsConnectedSumEquiv` is pullback along `connectedSumRegionMk`. -/
@[simp] theorem coe_periodicDomainsConnectedSumEquiv (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (P : (H₁.connectedSum H₂ z₁ z₂).periodicDomains) :
    (H₁.periodicDomainsConnectedSumEquiv H₂ z₁ z₂ P : Region₁ ⊕ Region₂ → ℤ) =
      P.1 ∘ H₁.connectedSumRegionMk H₂ z₁ z₂ := rfl

/-- Pulling back `(periodicDomainsConnectedSumEquiv).symm Q` along `connectedSumRegionMk` recovers
`Q.1`. -/
@[simp] theorem coe_periodicDomainsConnectedSumEquiv_symm_comp_mk (z₁ : Basepoint₁)
    (z₂ : Basepoint₂) (Q : (H₁.disjointSum H₂).periodicDomains) :
    ((H₁.periodicDomainsConnectedSumEquiv H₂ z₁ z₂).symm Q :
        H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) ∘ H₁.connectedSumRegionMk H₂ z₁ z₂ = Q.1 := rfl

/-- `H₁.connectedSum H₂ z₁ z₂` is weakly admissible if and only if both `H₁` and `H₂` are weakly
admissible. -/
@[simp, grind =] theorem weaklyAdmissible_connectedSum_iff (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    (H₁.connectedSum H₂ z₁ z₂).WeaklyAdmissible ↔ H₁.WeaklyAdmissible ∧ H₂.WeaklyAdmissible := by
  rw [← H₁.weaklyAdmissible_disjointSum_iff H₂, weaklyAdmissible_iff, weaklyAdmissible_iff]
  constructor
  · intro h Q hQ h0
    let P := (H₁.periodicDomainsConnectedSumEquiv H₂ z₁ z₂).symm ⟨Q, hQ⟩
    simpa [P] using congrArg (· ∘ H₁.connectedSumRegionMk H₂ z₁ z₂)
      (h P.1 P.2 fun q ↦ Quotient.inductionOn q fun r ↦ h0 r)
  · intro h P hP h0
    have hQ0 := h _ ((H₁.mem_periodicDomains_connectedSum_iff H₂ z₁ z₂ P).mp hP) fun r ↦ h0 _
    exact funext fun q ↦ Quotient.inductionOn q fun r ↦ congrFun hQ0 r

/-- Canonical `ZMod 2`-linear chain isomorphism between `H₁.connectedSum H₂ z₁ z₂` and
`H₁.disjointSum H₂`. -/
noncomputable def connectedSumChainEquivDisjointSum (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    ((H₁.connectedSum H₂ z₁ z₂).Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      ((H₁.disjointSum H₂).Generator →₀ ZMod 2) :=
  Finsupp.domLCongr (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂)

private theorem pointMeasure_connectedSum_eq {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    (D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) (p : Point₁ ⊕ Point₂) :
    (H₁.connectedSum H₂ z₁ z₂).pointMeasure D p =
      (H₁.disjointSum H₂).pointMeasure (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) p := by
  rw [pointMeasure_apply, pointMeasure_apply]; rfl

private theorem generatorPointMeasure_connectedSum_eq {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    (g : (H₁.connectedSum H₂ z₁ z₂).Generator) (D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ) :
    (H₁.connectedSum H₂ z₁ z₂).generatorPointMeasure g D =
      (H₁.disjointSum H₂).generatorPointMeasure (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g)
        (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) := by
  rw [generatorPointMeasure_apply, generatorPointMeasure_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ H₁.pointMeasure_connectedSum_eq H₂ D _

section WithFintypePoints

variable [Fintype Point₁] [Fintype Point₂] [DecidableEq Region₁] [DecidableEq Region₂]

/-- Any non-basepoint region `r₁ ≠ H₁.basepoint z₁` preserves its corner count in
`H₁.connectedSum H₂ z₁ z₂`. -/
@[simp] theorem cornerCount_connectedSum_inl_of_ne {z₁ : Basepoint₁} (z₂ : Basepoint₂)
    {r₁ : Region₁} (hne : r₁ ≠ H₁.basepoint z₁) :
    (H₁.connectedSum H₂ z₁ z₂).cornerCount
      (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁)) = H₁.cornerCount r₁ := by
  rw [← H₁.cornerCount_disjointSum_inl H₂ r₁, cornerCount_eq_card, cornerCount_eq_card,
    Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcr : (H₁.connectedSum H₂ z₁ z₂).cornerRegion x.1 x.2 =
      H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).cornerRegion x.1 x.2) := by
    rcases x with ⟨p, j⟩; rw [cornerRegion_eq, cornerRegion_eq]; fin_cases j <;> rfl
  rw [hcr]; congr 1; apply propext; rw [H₁.connectedSumRegionMk_eq_iff H₂]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, h⟩ | ⟨h, h'⟩)
  · exact h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd (Sum.inl.inj h') hne

/-- Any non-basepoint region `r₂ ≠ H₂.basepoint z₂` preserves its corner count in
`H₁.connectedSum H₂ z₁ z₂`. -/
@[simp] theorem cornerCount_connectedSum_inr_of_ne (z₁ : Basepoint₁) {z₂ : Basepoint₂}
    {r₂ : Region₂} (hne : r₂ ≠ H₂.basepoint z₂) :
    (H₁.connectedSum H₂ z₁ z₂).cornerCount
      (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr r₂)) = H₂.cornerCount r₂ := by
  rw [← H₁.cornerCount_disjointSum_inr H₂ r₂, cornerCount_eq_card, cornerCount_eq_card,
    Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcr : (H₁.connectedSum H₂ z₁ z₂).cornerRegion x.1 x.2 =
      H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).cornerRegion x.1 x.2) := by
    rcases x with ⟨p, j⟩; rw [cornerRegion_eq, cornerRegion_eq]; fin_cases j <;> rfl
  rw [hcr]; congr 1; apply propext; rw [H₁.connectedSumRegionMk_eq_iff H₂]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨h, h'⟩ | ⟨_, h⟩)
  · exact h
  · exact absurd (Sum.inr.inj h') hne
  · exact absurd h Sum.inr_ne_inl

/-- `H₁.connectedSum H₂ z₁ z₂` is nice for `connectedSumChi χ₁ χ₂ z₁ z₂` if and only if both `H₁`
and `H₂` are nice. -/
@[simp, grind =] theorem isNice_connectedSum_iff (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) :
    (H₁.connectedSum H₂ z₁ z₂).IsNice (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) ↔
      H₁.IsNice χ₁ ∧ H₂.IsNice χ₂ := by
  rw [isNice_iff, isNice_iff, isNice_iff]
  constructor
  · intro h
    refine ⟨fun r₁ hr₁ ↦ ?_, fun r₂ hr₂ ↦ ?_⟩
    · have hne : r₁ ≠ H₁.basepoint z₁ := (hr₁ z₁).symm
      have hq : ∀ w : ConnectedSumBasepoint z₁ z₂, (H₁.connectedSum H₂ z₁ z₂).basepoint w ≠
          H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁) :=
        Quotient.ind fun b heq ↦ by
          change H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).basepoint b) = _ at heq
          rcases b with b₁ | b₂ <;>
            rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h' | ⟨_, h'⟩ | ⟨h', h''⟩
          · exact hr₁ b₁ (Sum.inl.inj h')
          · exact Sum.inr_ne_inl h'.symm
          · exact Sum.inl_ne_inr h'
          · exact Sum.inr_ne_inl h'
          · exact Sum.inr_ne_inl h'.symm
          · exact hne (Sum.inl.inj h'')
      simpa [H₁.connectedSumChi_inl_of_ne H₂ χ₁ χ₂ z₂ hne,
        H₁.cornerCount_connectedSum_inl_of_ne H₂ z₂ hne] using h _ hq
    · have hne : r₂ ≠ H₂.basepoint z₂ := (hr₂ z₂).symm
      have hq : ∀ w : ConnectedSumBasepoint z₁ z₂, (H₁.connectedSum H₂ z₁ z₂).basepoint w ≠
          H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr r₂) :=
        Quotient.ind fun b heq ↦ by
          change H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).basepoint b) = _ at heq
          rcases b with b₁ | b₂ <;>
            rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Sum.inl_ne_inr h'
          · exact hne (Sum.inr.inj h₂)
          · exact Sum.inl_ne_inr h₁
          · exact hr₂ b₂ (Sum.inr.inj h')
          · exact Sum.inr_ne_inl h₁
          · exact Sum.inr_ne_inl h₂
      simpa [H₁.connectedSumChi_inr_of_ne H₂ χ₁ χ₂ z₁ hne,
        H₁.cornerCount_connectedSum_inr_of_ne H₂ z₁ hne] using h _ hq
  · rintro ⟨h₁, h₂⟩ q hq
    refine Quotient.inductionOn q (fun r hq ↦ ?_) hq
    change ∀ w, (H₁.connectedSum H₂ z₁ z₂).basepoint w ≠
      H₁.connectedSumRegionMk H₂ z₁ z₂ r at hq
    change H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂ (H₁.connectedSumRegionMk H₂ z₁ z₂ r) = 1 ∧
      ((H₁.connectedSum H₂ z₁ z₂).cornerCount (H₁.connectedSumRegionMk H₂ z₁ z₂ r) = 2 ∨
        (H₁.connectedSum H₂ z₁ z₂).cornerCount (H₁.connectedSumRegionMk H₂ z₁ z₂ r) = 4)
    rcases r with r₁ | r₂
    · have hr₁ : ∀ b₁ : Basepoint₁, H₁.basepoint b₁ ≠ r₁ := fun b₁ hb ↦
        hq (connectedSumBasepointMk z₁ z₂ (Sum.inl b₁)) (congrArg _ (congrArg Sum.inl hb))
      rw [H₁.connectedSumChi_inl_of_ne H₂ χ₁ χ₂ z₂ (hr₁ z₁).symm,
        H₁.cornerCount_connectedSum_inl_of_ne H₂ z₂ (hr₁ z₁).symm]
      exact h₁ r₁ hr₁
    · have hr₂ : ∀ b₂ : Basepoint₂, H₂.basepoint b₂ ≠ r₂ := fun b₂ hb ↦
        hq (connectedSumBasepointMk z₁ z₂ (Sum.inr b₂)) (congrArg _ (congrArg Sum.inr hb))
      rw [H₁.connectedSumChi_inr_of_ne H₂ χ₁ χ₂ z₁ (hr₂ z₂).symm,
        H₁.cornerCount_connectedSum_inr_of_ne H₂ z₁ (hr₂ z₂).symm]
      exact h₂ r₂ hr₂

variable [Fintype Region₁] [Fintype Region₂]

/-- On any domain `D` vanishing on the merged basepoint region, `eulerMeasure` on
`H₁.connectedSum H₂ z₁ z₂` equals `eulerMeasure` of its pullback on `H₁.disjointSum H₂`. -/
theorem eulerMeasure_connectedSum_of_basepoint_eq_zero {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) {D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ}
    (hz : D (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl (H₁.basepoint z₁))) = 0) :
    (H₁.connectedSum H₂ z₁ z₂).eulerMeasure (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) D =
      (H₁.disjointSum H₂).eulerMeasure (Sum.elim χ₁ χ₂)
        (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure]
  refine congrArg₂ (· - ·) ?_
    (Finset.sum_congr rfl fun p _ ↦ H₁.pointMeasure_connectedSum_eq H₂ D p)
  have hz₂ : D (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr (H₂.basepoint z₂))) = 0 := by
    rw [connectedSumRegionMk_inr_basepoint]; exact hz
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  let b₀ := H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl (H₁.basepoint z₁))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀), hz, Int.cast_zero, mul_zero,
    zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (H₁.basepoint z₁)), hz,
    Int.cast_zero, mul_zero, zero_add,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (H₂.basepoint z₂)), hz₂,
    Int.cast_zero, mul_zero, zero_add]
  let s₁ := (Finset.univ.erase (H₁.basepoint z₁)).image
    fun r₁ ↦ H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁)
  let s₂ := (Finset.univ.erase (H₂.basepoint z₂)).image
    fun r₂ ↦ H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr r₂)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hq₂
    rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq.symm with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Sum.inl_ne_inr h
    · exact Finset.ne_of_mem_erase hr₁ (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
  have hunion : Finset.univ.erase b₀ = s₁ ∪ s₂ := by
    ext q
    simp only [s₁, s₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image]
    refine Quotient.inductionOn q fun r ↦ ?_
    rcases r with r₁ | r₂
    · refine ⟨fun hne ↦ Or.inl ⟨r₁, fun h ↦ hne (congrArg _ (congrArg Sum.inl h)), rfl⟩, ?_⟩
      rintro (⟨r₁', hr₁', heq⟩ | ⟨r₂', hr₂', heq⟩) hb
      · rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp (heq.trans hb) with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact hr₁' (Sum.inl.inj h) | exact Sum.inl_ne_inr h
      · rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact Sum.inr_ne_inl h | exact hr₂' (Sum.inr.inj h)
    · refine ⟨fun hne ↦ Or.inr ⟨r₂, fun h ↦ hne ((congrArg _ (congrArg Sum.inr h)).trans
          (H₁.connectedSumRegionMk_inr_basepoint H₂ z₁ z₂)), rfl⟩, ?_⟩
      rintro (⟨r₁', hr₁', heq⟩ | ⟨r₂', hr₂', heq⟩) hb
      · rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact Sum.inl_ne_inr h | exact hr₁' (Sum.inl.inj h)
      · rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp (heq.trans hb) with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact Sum.inr_ne_inl h | exact hr₂' (Sum.inr.inj h)
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image fun r₁ hr₁ r₁' _ heq ↦ by
      rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl.inj h
      · exact absurd (Sum.inl.inj h) (Finset.ne_of_mem_erase hr₁)
      · exact absurd h Sum.inl_ne_inr]
    exact Finset.sum_congr rfl fun r₁ hr₁ ↦ by
      rw [H₁.connectedSumChi_inl_of_ne H₂ χ₁ χ₂ z₂ (Finset.ne_of_mem_erase hr₁)]
  · rw [Finset.sum_image fun r₂ hr₂ r₂' _ heq ↦ by
      rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inr.inj h
      · exact absurd h Sum.inr_ne_inl
      · exact absurd (Sum.inr.inj h) (Finset.ne_of_mem_erase hr₂)]
    exact Finset.sum_congr rfl fun r₂ hr₂ ↦ by
      rw [H₁.connectedSumChi_inr_of_ne H₂ χ₁ χ₂ z₁ (Finset.ne_of_mem_erase hr₂)]

/-- On any domain `D` vanishing on the merged basepoint region, `maslovIndex` on
`H₁.connectedSum H₂ z₁ z₂` equals `maslovIndex` of its pullback on `H₁.disjointSum H₂`. -/
theorem maslovIndex_connectedSum_of_basepoint_eq_zero {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (g h : (H₁.connectedSum H₂ z₁ z₂).Generator)
    {D : H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ}
    (hz : D (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl (H₁.basepoint z₁))) = 0) :
    (H₁.connectedSum H₂ z₁ z₂).maslovIndex (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) g h D =
      (H₁.disjointSum H₂).maslovIndex (Sum.elim χ₁ χ₂)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h)
        (D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂) := by
  rw [maslovIndex_apply, maslovIndex_apply,
    H₁.eulerMeasure_connectedSum_of_basepoint_eq_zero H₂ χ₁ χ₂ hz,
    H₁.generatorPointMeasure_connectedSum_eq H₂ g D,
    H₁.generatorPointMeasure_connectedSum_eq H₂ h D]

/-- Explicit bijection between `hatDomains` of `H₁.connectedSum H₂ z₁ z₂` and `hatDomains` of
`H₁.disjointSum H₂` via pullback along `connectedSumRegionMk`. -/
noncomputable def hatDomainsConnectedSumEquiv (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (g h : (H₁.connectedSum H₂ z₁ z₂).Generator) :
    ((H₁.connectedSum H₂ z₁ z₂).hatDomains (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) g h) ≃
      ((H₁.disjointSum H₂).hatDomains (Sum.elim χ₁ χ₂)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h)) where
  toFun D := ⟨D.1 ∘ H₁.connectedSumRegionMk H₂ z₁ z₂, by
    obtain ⟨hdom, hz, h0, hμ⟩ := mem_hatDomains_iff.mp D.2
    exact mem_hatDomains_iff.mpr ⟨(H₁.isDomainBetween_connectedSum_iff H₂ z₁ z₂ g h D.1).mp hdom,
      (H₁.forall_basepoint_connectedSum_eq_zero_iff H₂ z₁ z₂ D.1).mp hz, fun _ ↦ h0 _,
      (H₁.maslovIndex_connectedSum_of_basepoint_eq_zero H₂ χ₁ χ₂ g h
        (hz (connectedSumBasepointMk z₁ z₂ (Sum.inl z₁)))) ▸ hμ⟩⟩
  invFun E := ⟨H₁.descendConnectedSumDomain H₂ E.1
      ((mem_hatDomains_iff.mp E.2).2.1 (Sum.inl z₁))
      ((mem_hatDomains_iff.mp E.2).2.1 (Sum.inr z₂)), by
    obtain ⟨hdom, hz, h0, hμ⟩ := mem_hatDomains_iff.mp E.2
    have hz₁ : E.1 (Sum.inl (H₁.basepoint z₁)) = 0 := hz (Sum.inl z₁)
    have hz₂ : E.1 (Sum.inr (H₂.basepoint z₂)) = 0 := hz (Sum.inr z₂)
    let D := H₁.descendConnectedSumDomain H₂ E.1 hz₁ hz₂
    have hcomp : D ∘ H₁.connectedSumRegionMk H₂ z₁ z₂ = E.1 := rfl
    exact mem_hatDomains_iff.mpr
      ⟨by rw [H₁.isDomainBetween_connectedSum_iff H₂ z₁ z₂, hcomp]; exact hdom,
        (H₁.forall_basepoint_connectedSum_eq_zero_iff H₂ z₁ z₂ D).mpr hz,
        fun q ↦ Quotient.inductionOn q fun r ↦ h0 r,
        by rw [H₁.maslovIndex_connectedSum_of_basepoint_eq_zero H₂ χ₁ χ₂ g h hz₁, hcomp]
           exact hμ⟩⟩
  left_inv D := by cases D; ext q; exact Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Hat matrix coefficients of `H₁.connectedSum H₂ z₁ z₂` equal those of `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem hatCoefficient_connectedSum_eq_disjointSum (z₁ : Basepoint₁)
    (z₂ : Basepoint₂) (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (g h : (H₁.connectedSum H₂ z₁ z₂).Generator) :
    (H₁.connectedSum H₂ z₁ z₂).hatCoefficient (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) g h =
      (H₁.disjointSum H₂).hatCoefficient (Sum.elim χ₁ χ₂)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g)
        (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h) := by
  let e := H₁.hatDomainsConnectedSumEquiv H₂ z₁ z₂ χ₁ χ₂ g h
  rw [hatCoefficient_def, hatCoefficient_def,
    Set.ncard_congr (fun D hD ↦ (e ⟨D, hD⟩).1) (fun D hD ↦ (e ⟨D, hD⟩).2)
      (fun D₁ D₂ hD₁ hD₂ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
      (fun E hE ↦ ⟨(e.symm ⟨E, hE⟩).1, (e.symm ⟨E, hE⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨E, hE⟩)⟩)]

/-- `connectedSumChainEquivDisjointSum` intertwines the hat differentials of
`H₁.connectedSum H₂ z₁ z₂` and `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem connectedSumChainEquivDisjointSum_hatDifferential (z₁ : Basepoint₁)
    (z₂ : Basepoint₂) (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (c : (H₁.connectedSum H₂ z₁ z₂).Generator →₀ ZMod 2) :
    H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂
      ((H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) c) =
      (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂)
        (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂ c) := by
  refine LinearMap.congr_fun
    (show (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).toLinearMap ∘ₗ
        (H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) =
      (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) ∘ₗ
        (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).toLinearMap from ?_) c
  ext g y
  obtain ⟨h, rfl⟩ := (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂).surjective y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  change (Finsupp.domLCongr (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂))
      ((H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        (Finsupp.single g 1)) (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h) =
    ((H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂)
      ((Finsupp.domLCongr (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂) : _ ≃ₗ[ZMod 2] _)
        (Finsupp.single g 1))) (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ h)
  rw [Finsupp.domLCongr_single, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, hatDifferential_single_apply,
    hatDifferential_single_apply, hatCoefficient_connectedSum_eq_disjointSum]

/-- Canonical `ZMod 2`-linear isomorphism between `hatHomology` of `H₁.connectedSum H₂ z₁ z₂` and
`hatHomology` of `H₁.disjointSum H₂`. -/
noncomputable def connectedSumHatHomologyEquivDisjointSum (z₁ : Basepoint₁) (z₂ : Basepoint₂)
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) :
    (H₁.connectedSum H₂ z₁ z₂).hatHomology (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) ≃ₗ[ZMod 2]
      (H₁.disjointSum H₂).hatHomology (Sum.elim χ₁ χ₂) := by
  let e := H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂
  have hcyc : ∀ c, e c ∈ (H₁.disjointSum H₂).hatCycles (Sum.elim χ₁ χ₂) ↔
      c ∈ (H₁.connectedSum H₂ z₁ z₂).hatCycles (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) := fun c ↦ by
    rw [mem_hatCycles_iff, mem_hatCycles_iff,
      ← H₁.connectedSumChainEquivDisjointSum_hatDifferential H₂ z₁ z₂ χ₁ χ₂ c,
      LinearEquiv.map_eq_zero_iff]
  let eC : (H₁.connectedSum H₂ z₁ z₂).hatCycles (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) ≃ₗ[ZMod 2]
      (H₁.disjointSum H₂).hatCycles (Sum.elim χ₁ χ₂) :=
    { toFun := fun z ↦ ⟨e z.1, (hcyc z.1).mpr z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      invFun := fun z ↦ ⟨e.symm z.1, (hcyc (e.symm z.1)).mp (by simp [e, z.2])⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  refine Submodule.Quotient.equiv _ _ eC ?_
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_hatBoundariesInCycles_iff,
    mem_hatBoundaries_iff]
  exact ⟨fun ⟨w, ⟨b, hb⟩, hw⟩ ↦ ⟨e b, by subst hw; simp [eC, e, ← hb]⟩,
    fun ⟨b, hb⟩ ↦ ⟨eC.symm z, ⟨e.symm b, e.injective (by simp [eC, e, hb])⟩, eC.apply_symm_apply z⟩⟩

end WithFintypePoints

end WithNonempty

end ConnectedSumProperties

/-! ### Nontriviality and concrete connected-sum witnesses -/

section Witnesses

/-- Whenever `Region₁` has at least two distinct regions, `H₁.ConnectedSumRegion H₂ z₁ z₂` is
nontrivial because `Sum.inl` is injective on regions away from the merged basepoint pair. -/
instance instNontrivialConnectedSumRegion {n₁ n₂ : ℕ}
    {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
    (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
    (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
    [Nontrivial Region₁] (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    Nontrivial (H₁.ConnectedSumRegion H₂ z₁ z₂) := by
  obtain ⟨r₁, r₁', hr⟩ := exists_pair_ne Region₁
  refine ⟨H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁),
    H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁'), fun heq ↦ ?_⟩
  rcases (H₁.connectedSumRegionMk_eq_iff H₂).mp heq with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact hr (Sum.inl.inj h)
  · exact Sum.inr_ne_inl h.symm
  · exact Sum.inl_ne_inr h

/-- Positive admissibility and niceness witness: the pointed connected sum of two copies of the
genus-one `S¹ × S²` diagram pointed in the annulus is both weakly admissible and nice for
`connectedSumChi ![0, 1, 1] ![0, 1, 1] () ()`. -/
theorem weaklyAdmissible_and_isNice_circleTimesSphere_connectedSum :
    ((circleTimesSphere 0).connectedSum (circleTimesSphere 0) () ()).WeaklyAdmissible ∧
      ((circleTimesSphere 0).connectedSum (circleTimesSphere 0) () ()).IsNice
        ((circleTimesSphere 0).connectedSumChi (circleTimesSphere 0) ![0, 1, 1] ![0, 1, 1] () ()) :=
  ⟨((circleTimesSphere 0).weaklyAdmissible_connectedSum_iff (circleTimesSphere 0) () ()).mpr
      ⟨weaklyAdmissible_circleTimesSphere_zero, weaklyAdmissible_circleTimesSphere_zero⟩,
    ((circleTimesSphere 0).isNice_connectedSum_iff (circleTimesSphere 0) () ()
      ![0, 1, 1] ![0, 1, 1]).mpr
      ⟨(isNice_circleTimesSphere_iff 0).mpr rfl, (isNice_circleTimesSphere_iff 0).mpr rfl⟩⟩

/-- Multi-basepoint admissibility and niceness witness on a nontrivial basepoint carrier `Fin 2`:
the pointed connected sum of `trefoil (![0, 1] : Fin 2 → Fin 3)` at basepoint `0 : Fin 2` with
`circleTimesSphere 0` has nontrivial `ConnectedSumBasepoint` and is weakly admissible and nice. -/
theorem weaklyAdmissible_and_isNice_doublyPointed_trefoil_connectedSum :
    Nontrivial (ConnectedSumBasepoint (0 : Fin 2) ()) ∧
      ((trefoil (![0, 1] : Fin 2 → Fin 3)).connectedSum
        (circleTimesSphere 0) 0 ()).WeaklyAdmissible ∧
      ((trefoil (![0, 1] : Fin 2 → Fin 3)).connectedSum (circleTimesSphere 0) 0 ()).IsNice
        ((trefoil (![0, 1] : Fin 2 → Fin 3)).connectedSumChi (circleTimesSphere 0)
          1 ![0, 1, 1] 0 ()) := by
  have hnice₁ : (trefoil (![0, 1] : Fin 2 → Fin 3)).IsNice 1 := by
    rw [isNice_iff]; intro r hr; fin_cases r
    · exact absurd (by simp [trefoil_basepoint]) (hr 0)
    · exact absurd (by simp [trefoil_basepoint]) (hr 1)
    · simp [cornerCount_trefoil]
  exact ⟨inferInstance,
    ((trefoil (![0, 1] : Fin 2 → Fin 3)).weaklyAdmissible_connectedSum_iff
      (circleTimesSphere 0) 0 ()).mpr
      ⟨weaklyAdmissible_trefoil, weaklyAdmissible_circleTimesSphere_zero⟩,
    ((trefoil (![0, 1] : Fin 2 → Fin 3)).isNice_connectedSum_iff
      (circleTimesSphere 0) 0 () 1 ![0, 1, 1]).mpr
      ⟨hnice₁, (isNice_circleTimesSphere_iff 0).mpr rfl⟩⟩

/-- Negative niceness witness on a weakly admissible connected sum: the pointed connected sum of the
singly pointed trefoil diagram `trefoil (fun _ : Unit ↦ 1)` with `circleTimesSphere 0` is weakly
admissible, but is not nice for any left Euler assignment `χ₁` (`cornerCount 0 = 8 ∉ {2, 4}`). -/
theorem not_isNice_trefoil_connectedSum_circleTimesSphere (χ₁ : Fin 3 → ℤ) :
    ((trefoil (fun _ : Unit ↦ 1)).connectedSum (circleTimesSphere 0) () ()).WeaklyAdmissible ∧
      ¬ ((trefoil (fun _ : Unit ↦ 1)).connectedSum (circleTimesSphere 0) () ()).IsNice
        ((trefoil (fun _ : Unit ↦ 1)).connectedSumChi (circleTimesSphere 0)
          χ₁ ![0, 1, 1] () ()) := by
  refine ⟨((trefoil (fun _ : Unit ↦ 1)).weaklyAdmissible_connectedSum_iff
      (circleTimesSphere 0) () ()).mpr
      ⟨weaklyAdmissible_trefoil, weaklyAdmissible_circleTimesSphere_zero⟩, fun hnice ↦ ?_⟩
  have hleft := (((trefoil (fun _ : Unit ↦ 1)).isNice_connectedSum_iff (circleTimesSphere 0) () ()
    χ₁ ![0, 1, 1]).mp hnice).1
  have h0 := (isNice_iff.mp hleft) 0 (fun _ ↦ by rw [trefoil_basepoint]; decide)
  rw [cornerCount_trefoil] at h0
  exact h0.2.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))

/-- Active generator-count and hat-homology evaluation witness on lens-space diagrams: the disjoint
sum and pointed connected sum of `lensSpace p₁ q₁ r₁` and `lensSpace p₂ q₂ r₂` both have `p₁ * p₂`
generators, vanishing hat differentials, and `ZMod 2`-dimension `p₁ * p₂` on `hatHomology`. -/
theorem finrank_hatHomology_lensSpace_connectedSum_of_disjointSum
    (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂]
    (q₁ : (ZMod p₁)ˣ) (q₂ : (ZMod p₂)ˣ) (r₁ : ZMod p₁) (r₂ : ZMod p₂) :
    Fintype.card ((lensSpace p₁ q₁ r₁).disjointSum (lensSpace p₂ q₂ r₂)).Generator = p₁ * p₂ ∧
      Module.finrank (ZMod 2)
        (((lensSpace p₁ q₁ r₁).connectedSum (lensSpace p₂ q₂ r₂) () ()).hatHomology
          ((lensSpace p₁ q₁ r₁).connectedSumChi (lensSpace p₂ q₂ r₂) 1 1 () ())) = p₁ * p₂ := by
  have hcard :
      Fintype.card ((lensSpace p₁ q₁ r₁).disjointSum (lensSpace p₂ q₂ r₂)).Generator = p₁ * p₂ := by
    change Fintype.card
      ((lensSpace p₁ q₁ r₁).toHeegaardIntersectionSystem.disjointSum
        (lensSpace p₂ q₂ r₂).toHeegaardIntersectionSystem).Generator = p₁ * p₂
    rw [HeegaardIntersectionSystem.card_generator_disjointSum,
      card_generator_lensSpace, card_generator_lensSpace]
  refine ⟨hcard, ?_⟩
  rw [((lensSpace p₁ q₁ r₁).connectedSumHatHomologyEquivDisjointSum
    (lensSpace p₂ q₂ r₂) () () 1 1).finrank_eq]
  have hdiff0 : ((lensSpace p₁ q₁ r₁).disjointSum (lensSpace p₂ q₂ r₂)).hatDifferential
      (Sum.elim (1 : ZMod p₁ → ℤ) (1 : ZMod p₂ → ℤ)) = 0 := by
    refine hatDifferential_eq_zero_iff.mpr fun g h ↦ ?_
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ :=
      ((lensSpace p₁ q₁ r₁).disjointSumGeneratorEquiv (lensSpace p₂ q₂ r₂)).symm.surjective g
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ :=
      ((lensSpace p₁ q₁ r₁).disjointSumGeneratorEquiv (lensSpace p₂ q₂ r₂)).symm.surjective h
    refine hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (Set.eq_empty_of_forall_notMem fun D hD ↦ ?_)
    obtain ⟨hdom, hz, h0, hμ⟩ := mem_hatDomains_iff.mp hD
    obtain ⟨hdom₁, hdom₂⟩ := ((lensSpace p₁ q₁ r₁).isDomainBetween_disjointSum_iff
      (lensSpace p₂ q₂ r₂) x₁ y₁ x₂ y₂ D).mp hdom
    obtain rfl : x₁ = y₁ := exists_isDomainBetween_lensSpace_iff.mp ⟨D ∘ Sum.inl, hdom₁⟩
    obtain rfl : x₂ = y₂ := exists_isDomainBetween_lensSpace_iff.mp ⟨D ∘ Sum.inr, hdom₂⟩
    have hwa : ((lensSpace p₁ q₁ r₁).disjointSum (lensSpace p₂ q₂ r₂)).WeaklyAdmissible :=
      ((lensSpace p₁ q₁ r₁).weaklyAdmissible_disjointSum_iff (lensSpace p₂ q₂ r₂)).mpr
        ⟨weaklyAdmissible_lensSpace, weaklyAdmissible_lensSpace⟩
    exact Set.notMem_empty D (hwa.hatDomains_self (Sum.elim (1 : ZMod p₁ → ℤ) (1 : ZMod p₂ → ℤ))
      (((lensSpace p₁ q₁ r₁).disjointSumGeneratorEquiv (lensSpace p₂ q₂ r₂)).symm (x₁, x₂)) ▸
      mem_hatDomains_iff.mpr ⟨hdom, hz, h0, hμ⟩)
  rw [finrank_hatHomology_of_eq_zero hdiff0, hcard]

end Witnesses

end TauCeti.HeegaardRegionSystem

end
