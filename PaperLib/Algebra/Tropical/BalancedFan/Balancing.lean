module

public import PaperLib.Algebra.Tropical.BalancedFan.RationalCone

/-!
# Polyhedral Quasifans, Ridge Balancing, and Planar Tropical Fan Witnesses

This module develops face closures (`WeightedConeComplex.faceClosure`), polyhedral quasifans
(`WeightedConeComplex.IsPolyhedralQuasifan`), codimension-one incident ridge facets
(`WeightedConeComplex.incidentRidgeFacets`), zero-tension ridge balancing
(`WeightedConeComplex.IsBalancedAtRidge`), and balanced rational polyhedral fans
(`WeightedConeComplex.IsBalancedRationalFan`) in $\mathbb{R}^n$, together with generator-choice
invariance of ridge balancing and $2$D separation witnesses on $\mathbb{R}^2$
(`WeightedConeComplex.standardTropLineFan2D`, `WeightedConeComplex.unbalancedSingleRayFan2D`).

## Main declarations

- `WeightedConeComplex.faceClosure`, `WeightedConeComplex.IsPolyhedralQuasifan`,
  `WeightedConeComplex.isPolyhedralQuasifan_iff_inf_isFaceOf_of_isRationalCone`
- `WeightedConeComplex.incidentRidgeFacets`, `WeightedConeComplex.IsBalancedAtRidge`,
  `WeightedConeComplex.ridgeTension_mem_coneSpan_iff_of_isOutwardRidgeGenerator`,
  `WeightedConeComplex.isBalancedAtRidge_iff_exists`
- `WeightedConeComplex.IsBalancedRationalFan`
- `WeightedConeComplex.standardTropLineFan2D`, `WeightedConeComplex.support_standardTropLineFan2D`,
  `WeightedConeComplex.isBalancedRationalFan_standardTropLineFan2D`
- `WeightedConeComplex.unbalancedSingleRayFan2D`,
  `WeightedConeComplex.not_isBalancedRationalFan_unbalancedSingleRayFan2D`,
  `WeightedConeComplex.exists_isBalancedRationalFan_nontrivial`,
  `WeightedConeComplex.exists_not_isBalancedRationalFan_nontrivial`
-/

@[expose] public section

namespace WeightedConeComplex

section

variable {n : ℕ}

/-- Face closure $\{\tau \mid \exists \sigma \in \Sigma(\mathcal{F}),\; \tau \preceq \sigma\}$ of
the facets of a weighted cone complex $\mathcal{F}$. -/
def faceClosure (F : WeightedConeComplex n) : Set (PointedCone ℝ (Fin n → ℝ)) :=
  {τ | ∃ σ ∈ F.cones, τ.IsFaceOf σ}

/-- Membership characterization for `WeightedConeComplex.faceClosure`. -/
@[simp, grind =] lemma mem_faceClosure_iff {F : WeightedConeComplex n}
    {τ : PointedCone ℝ (Fin n → ℝ)} :
    τ ∈ F.faceClosure ↔ ∃ σ ∈ F.cones, τ.IsFaceOf σ := Iff.rfl

/-- Polyhedral quasifan predicate on the face closure of $\Sigma(\mathcal{F})$: `F.faceClosure` is
finite, consists of H-polyhedral cones, is closed under faces, and every pairwise intersection
$\tau_1 \sqcap \tau_2$ in `F.faceClosure` is an extremal face of $\tau_1$ (and hence of
$\tau_2$). -/
def IsPolyhedralQuasifan (F : WeightedConeComplex n) : Prop :=
  F.faceClosure.Finite ∧
  (∀ τ ∈ F.faceClosure, τ.IsHPolyhedral) ∧
  (∀ σ ∈ F.faceClosure, ∀ τ : PointedCone ℝ (Fin n → ℝ),
    τ.IsFaceOf σ → τ ∈ F.faceClosure) ∧
  (∀ τ₁ ∈ F.faceClosure, ∀ τ₂ ∈ F.faceClosure, (τ₁ ⊓ τ₂).IsFaceOf τ₁)

/-- Equivalence unfolding `WeightedConeComplex.IsPolyhedralQuasifan`. -/
@[grind =] lemma isPolyhedralQuasifan_iff {F : WeightedConeComplex n} :
    F.IsPolyhedralQuasifan ↔
      F.faceClosure.Finite ∧
      (∀ τ ∈ F.faceClosure, τ.IsHPolyhedral) ∧
      (∀ σ ∈ F.faceClosure, ∀ τ : PointedCone ℝ (Fin n → ℝ),
        τ.IsFaceOf σ → τ ∈ F.faceClosure) ∧
      (∀ τ₁ ∈ F.faceClosure, ∀ τ₂ ∈ F.faceClosure,
        (τ₁ ⊓ τ₂).IsFaceOf τ₁) := Iff.rfl

/-- In a polyhedral quasifan, the intersection $\tau_1 \sqcap \tau_2$ of two faces is an extremal
face of the right factor $\tau_2$. -/
lemma IsPolyhedralQuasifan.inf_isFaceOf_right {F : WeightedConeComplex n}
    (hF : F.IsPolyhedralQuasifan) {τ₁ τ₂ : PointedCone ℝ (Fin n → ℝ)}
    (h₁ : τ₁ ∈ F.faceClosure) (h₂ : τ₂ ∈ F.faceClosure) :
    (τ₁ ⊓ τ₂).IsFaceOf τ₂ :=
  inf_comm τ₁ τ₂ ▸ hF.2.2.2 τ₂ h₂ τ₁ h₁

/-- When every facet $C \in \Sigma(\mathcal{F})$ is rational, `F.IsPolyhedralQuasifan` holds iff
every pair of facets $C_1, C_2 \in \Sigma(\mathcal{F})$ intersects in a face of $C_1$. -/
theorem isPolyhedralQuasifan_iff_inf_isFaceOf_of_isRationalCone {F : WeightedConeComplex n}
    (hrat : ∀ C ∈ F.cones, C.IsRationalCone) :
    F.IsPolyhedralQuasifan ↔
      ∀ C₁ ∈ F.cones, ∀ C₂ ∈ F.cones, (C₁ ⊓ C₂).IsFaceOf C₁ := by
  refine ⟨fun h C₁ h₁ C₂ h₂ ↦
    h.2.2.2 C₁ ⟨C₁, h₁, PointedCone.IsFaceOf.refl C₁⟩
      C₂ ⟨C₂, h₂, PointedCone.IsFaceOf.refl C₂⟩,
    fun hinf ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h_eq : F.faceClosure = ⋃ σ ∈ (F.cones : Set (PointedCone ℝ (Fin n → ℝ))),
        {τ : PointedCone ℝ (Fin n → ℝ) | τ.IsFaceOf σ} := by ext τ; simp [faceClosure]
    rw [h_eq]
    refine F.cones.finite_toSet.biUnion fun σ hσ ↦ ?_
    have : Finite σ.Face := PointedCone.FG.finite_face (hrat σ hσ).fg
    have hrange : {τ : PointedCone ℝ (Fin n → ℝ) | τ.IsFaceOf σ} =
        Set.range fun E : σ.Face ↦ E.toPointedCone := by
      ext τ; exact ⟨fun h ↦ ⟨⟨τ, h⟩, rfl⟩, fun ⟨E, hE⟩ ↦ hE ▸ E.isFaceOf⟩
    exact hrange ▸ Set.finite_range _
  · rintro τ ⟨σ, hσ, hτσ⟩; exact ((hrat σ hσ).of_isFaceOf hτσ).isHPolyhedral
  · rintro τ ⟨σ, hσ, hτσ⟩ υ hυτ; exact ⟨σ, hσ, hυτ.trans hτσ⟩
  · rintro σ' ⟨σ, hσ, hσ'⟩ τ' ⟨τ, hτ, hτ'⟩
    have hστ : (σ ⊓ τ).IsFaceOf τ := inf_comm σ τ ▸ hinf τ hτ σ hσ
    have hface : (τ' ⊓ (σ ⊓ τ)).IsFaceOf σ :=
      ((PointedCone.IsFaceOf.isFaceOf_iff_le (hτ'.inf_left hστ) hστ).2 inf_le_right).trans
        (hinf σ hσ τ hτ)
    have heq : σ' ⊓ (τ' ⊓ (σ ⊓ τ)) = σ' ⊓ τ' :=
      le_antisymm (inf_le_inf_left _ inf_le_left)
        (le_inf inf_le_left (le_inf inf_le_right
          (le_inf (inf_le_left.trans hσ'.le) (inf_le_right.trans hτ'.le))))
    exact (PointedCone.IsFaceOf.isFaceOf_iff_le (heq ▸ hσ'.inf_left hface) hσ').2 inf_le_left

/-- Finite set of facets $\sigma \in \Sigma(\mathcal{F})$ containing $\tau$ as a codimension-one
extremal face ($\tau \preceq \sigma$ and $\dim(\tau) + 1 = \dim(\sigma)$). -/
noncomputable def incidentRidgeFacets (F : WeightedConeComplex n)
    (τ : PointedCone ℝ (Fin n → ℝ)) : Finset (PointedCone ℝ (Fin n → ℝ)) := by
  classical exact F.cones.filter fun σ ↦ τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim

/-- Membership characterization for `WeightedConeComplex.incidentRidgeFacets`. -/
@[simp, grind =] lemma mem_incidentRidgeFacets_iff {F : WeightedConeComplex n}
    {τ σ : PointedCone ℝ (Fin n → ℝ)} :
    σ ∈ F.incidentRidgeFacets τ ↔
      σ ∈ F.cones ∧ τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim := by
  classical simp [incidentRidgeFacets]

/-- Zero-tension balancing of $\mathcal{F}$ along a codimension-one ridge $\tau$: for every
assignment $\sigma \mapsto v_\sigma$ of outward primitive ridge generators along $\tau$ on
`F.incidentRidgeFacets τ`, $\iota(\sum_\sigma w_{\mathcal{F}}(\sigma)\, v_\sigma) \in
\mathrm{span}_{\mathbb{R}}(\tau)$. -/
def IsBalancedAtRidge (F : WeightedConeComplex n) (τ : PointedCone ℝ (Fin n → ℝ)) : Prop :=
  ∀ v : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ),
    (∀ σ ∈ F.incidentRidgeFacets τ, σ.IsOutwardRidgeGenerator τ (v σ)) →
      intVecToReal (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v σ) ∈ τ.coneSpan

/-- Equivalence unfolding `WeightedConeComplex.IsBalancedAtRidge`. -/
@[grind =] lemma isBalancedAtRidge_iff {F : WeightedConeComplex n}
    {τ : PointedCone ℝ (Fin n → ℝ)} :
    F.IsBalancedAtRidge τ ↔
      ∀ v : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ),
        (∀ σ ∈ F.incidentRidgeFacets τ, σ.IsOutwardRidgeGenerator τ (v σ)) →
          intVecToReal (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v σ) ∈
            τ.coneSpan := Iff.rfl

/-- **Generator-choice invariance of ridge balancing**: any two assignments $v_1, v_2$ of outward
primitive ridge generators on `F.incidentRidgeFacets τ` satisfy the ridge tension condition
simultaneously. -/
theorem ridgeTension_mem_coneSpan_iff_of_isOutwardRidgeGenerator {F : WeightedConeComplex n}
    {τ : PointedCone ℝ (Fin n → ℝ)}
    {v₁ v₂ : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ)}
    (hv₁ : ∀ σ ∈ F.incidentRidgeFacets τ, σ.IsOutwardRidgeGenerator τ (v₁ σ))
    (hv₂ : ∀ σ ∈ F.incidentRidgeFacets τ, σ.IsOutwardRidgeGenerator τ (v₂ σ)) :
    intVecToReal (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) ∈ τ.coneSpan ↔
      intVecToReal (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ) ∈
        τ.coneSpan := by
  simp only [← PointedCone.mem_coneLattice_iff]
  have hdiff : (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) -
      (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ) ∈ τ.coneLattice := by
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun σ hσ ↦ ?_
    rw [← nsmul_sub (v₁ σ) (v₂ σ) (F.weight σ)]
    exact τ.coneLattice.nsmul_mem
      (PointedCone.sub_mem_coneLattice_of_isOutwardRidgeGenerator (hv₁ σ hσ) (hv₂ σ hσ)) _
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have heq : (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ) =
        (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) -
          ((∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) -
            (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ)) := by abel
    exact heq ▸ τ.coneLattice.sub_mem h1 hdiff
  · have heq : (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) =
        ((∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₁ σ) -
          (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ)) +
          (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v₂ σ) := by abel
    exact heq ▸ τ.coneLattice.add_mem hdiff h2

/-- When all incident facets in `F.incidentRidgeFacets τ` are rational, `F.IsBalancedAtRidge τ`
holds iff *some* choice of outward primitive ridge generators has tension in
$\mathrm{span}_{\mathbb{R}}(\tau)$. -/
theorem isBalancedAtRidge_iff_exists {F : WeightedConeComplex n}
    {τ : PointedCone ℝ (Fin n → ℝ)}
    (hrat : ∀ σ ∈ F.incidentRidgeFacets τ, σ.IsRationalCone) :
    F.IsBalancedAtRidge τ ↔
      ∃ v : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ),
        (∀ σ ∈ F.incidentRidgeFacets τ, σ.IsOutwardRidgeGenerator τ (v σ)) ∧
        intVecToReal (∑ σ ∈ F.incidentRidgeFacets τ, F.weight σ • v σ) ∈
          τ.coneSpan := by
  classical
  refine ⟨fun hbal ↦ ?_, fun ⟨v₀, hv₀, hsum⟩ v hv ↦
    (ridgeTension_mem_coneSpan_iff_of_isOutwardRidgeGenerator hv₀ hv).mp hsum⟩
  have hex : ∀ σ : PointedCone ℝ (Fin n → ℝ),
      ∃ u : Fin n → ℤ,
        σ ∈ F.incidentRidgeFacets τ → σ.IsOutwardRidgeGenerator τ u := fun σ ↦ by
    by_cases hσ : σ ∈ F.incidentRidgeFacets τ
    · rcases mem_incidentRidgeFacets_iff.mp hσ with ⟨_, hface, hdim⟩
      obtain ⟨u, hu⟩ := (hrat σ hσ).exists_isOutwardRidgeGenerator hface hdim
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ absurd h hσ⟩
  choose v hv using hex
  exact ⟨v, fun σ hσ ↦ hv σ hσ, hbal v fun σ hσ ↦ hv σ hσ⟩

/-- A weighted cone complex $\mathcal{F}$ is a *balanced rational polyhedral fan*
(`WeightedConeComplex.IsBalancedRationalFan`) if every $C \in \Sigma(\mathcal{F})$ is rational with
$w_{\mathcal{F}}(C) > 0$ and $\dim(C) = \dim(\mathcal{F})$, `F.faceClosure` is a polyhedral
quasifan, and $\mathcal{F}$ satisfies zero-tension balancing along every codimension-one face
$\tau$ of a facet of $\mathcal{F}$. -/
def IsBalancedRationalFan (F : WeightedConeComplex n) : Prop :=
  (∀ C ∈ F.cones, C.IsRationalCone ∧ 0 < F.weight C ∧ C.coneDim = F.complexDim) ∧
  F.IsPolyhedralQuasifan ∧
  (∀ τ : PointedCone ℝ (Fin n → ℝ),
    (∃ σ ∈ F.cones, τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim) → F.IsBalancedAtRidge τ)

/-- Equivalence unfolding `WeightedConeComplex.IsBalancedRationalFan`. -/
@[grind =] lemma isBalancedRationalFan_iff {F : WeightedConeComplex n} :
    F.IsBalancedRationalFan ↔
      (∀ C ∈ F.cones, C.IsRationalCone ∧ 0 < F.weight C ∧ C.coneDim = F.complexDim) ∧
      F.IsPolyhedralQuasifan ∧
      (∀ τ : PointedCone ℝ (Fin n → ℝ),
        (∃ σ ∈ F.cones, τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim) →
          F.IsBalancedAtRidge τ) := Iff.rfl

/-- Every facet of a balanced rational polyhedral fan is a rational cone. -/
lemma IsBalancedRationalFan.isRationalCone {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) {C : PointedCone ℝ (Fin n → ℝ)} (hC : C ∈ F.cones) :
    C.IsRationalCone := (hF.1 C hC).1

/-- Every facet of a balanced rational polyhedral fan has strictly positive weight. -/
lemma IsBalancedRationalFan.weight_pos {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) {C : PointedCone ℝ (Fin n → ℝ)} (hC : C ∈ F.cones) :
    0 < F.weight C := (hF.1 C hC).2.1

/-- Every balanced rational polyhedral fan is a pure cone complex. -/
lemma IsBalancedRationalFan.isPureComplex {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) : F.IsPureComplex := fun C hC ↦ (hF.1 C hC).2.2

/-- Every balanced rational polyhedral fan is a polyhedral quasifan. -/
lemma IsBalancedRationalFan.isPolyhedralQuasifan {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) : F.IsPolyhedralQuasifan := hF.2.1

/-- A balanced rational polyhedral fan is balanced at every codimension-one ridge face of a
facet. -/
lemma IsBalancedRationalFan.isBalancedAtRidge {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) {τ : PointedCone ℝ (Fin n → ℝ)}
    (hτ : ∃ σ ∈ F.cones, τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim) :
    F.IsBalancedAtRidge τ := hF.2.2 τ hτ

end

private lemma mem_intRay_neg_e0_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![-1, 0] : Fin 2 → ℤ) ↔ x 0 ≤ 0 ∧ x 1 = 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 0, by linarith, ?_⟩⟩
  ext i; fin_cases i <;> simp [hx1]

private lemma mem_intRay_neg_e1_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![0, -1] : Fin 2 → ℤ) ↔ x 0 = 0 ∧ x 1 ≤ 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 1, by linarith, ?_⟩⟩
  ext i; fin_cases i <;> simp [hx0]

private lemma mem_intRay_diag_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![1, 1] : Fin 2 → ℤ) ↔ 0 ≤ x 0 ∧ x 0 = x 1 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx01⟩ ↦ ⟨x 0, hx0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hx01]

/-- Standard planar tropical line fan in $\mathbb{R}^2$ with unit-weight rays generated by
$(-1, 0)$, $(0, -1)$, and $(1, 1)$. -/
noncomputable def standardTropLineFan2D : WeightedConeComplex 2 where
  cones := by
    classical
    exact {PointedCone.intRay ![-1, 0], PointedCone.intRay ![0, -1], PointedCone.intRay ![1, 1]}
  weight := fun _ ↦ 1

/-- Membership characterization for the three rays of `standardTropLineFan2D`. -/
@[simp] lemma mem_cones_standardTropLineFan2D_iff {C : PointedCone ℝ (Fin 2 → ℝ)} :
    C ∈ standardTropLineFan2D.cones ↔ C = PointedCone.intRay ![-1, 0] ∨
      C = PointedCone.intRay ![0, -1] ∨ C = PointedCone.intRay ![1, 1] := by
  classical simp [standardTropLineFan2D]

/-- Every cone has weight $1$ in `standardTropLineFan2D`. -/
@[simp] lemma weight_standardTropLineFan2D (C : PointedCone ℝ (Fin 2 → ℝ)) :
    standardTropLineFan2D.weight C = 1 := rfl

/-- `standardTropLineFan2D.support` equals `zeroTropConfigHypersurface` of the planar line. -/
theorem support_standardTropLineFan2D :
    standardTropLineFan2D.support =
      TropicalPolynomial.zeroTropConfigHypersurface
        TropicalPolynomial.standardTropLineConfig2D := by
  ext x
  rw [mem_support_iff,
    TropicalPolynomial.mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff]
  simp only [mem_cones_standardTropLineFan2D_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, rfl | rfl | rfl, hx⟩
    · rcases mem_intRay_neg_e0_iff.mp hx with ⟨hx0, hx1⟩; exact Or.inr (Or.inl ⟨hx1, hx0⟩)
    · exact Or.inl (mem_intRay_neg_e1_iff.mp hx)
    · rcases mem_intRay_diag_iff.mp hx with ⟨hx0, hx01⟩; exact Or.inr (Or.inr ⟨hx01, hx0⟩)
  · rintro (h1 | ⟨hx1, hx0⟩ | ⟨hx01, hx0⟩)
    · exact ⟨_, Or.inr (Or.inl rfl), mem_intRay_neg_e1_iff.mpr h1⟩
    · exact ⟨_, Or.inl rfl, mem_intRay_neg_e0_iff.mpr ⟨hx0, hx1⟩⟩
    · exact ⟨_, Or.inr (Or.inr rfl), mem_intRay_diag_iff.mpr ⟨hx0, hx01⟩⟩

/-- `standardTropLineFan2D` is a balanced rational polyhedral fan in $\mathbb{R}^2$. -/
theorem isBalancedRationalFan_standardTropLineFan2D :
    standardTropLineFan2D.IsBalancedRationalFan := by
  classical
  let r0 := PointedCone.intRay (![-1, 0] : Fin 2 → ℤ)
  let r1 := PointedCone.intRay (![0, -1] : Fin 2 → ℤ)
  let r2 := PointedCone.intRay (![1, 1] : Fin 2 → ℤ)
  have hg0 : r0.IsOutwardRidgeGenerator ⊥ ![-1, 0] :=
    PointedCone.isOutwardRidgeGenerator_bot_intRay (i₀ := 0) (Or.inr rfl)
  have hg1 : r1.IsOutwardRidgeGenerator ⊥ ![0, -1] :=
    PointedCone.isOutwardRidgeGenerator_bot_intRay (i₀ := 1) (Or.inr rfl)
  have hg2 : r2.IsOutwardRidgeGenerator ⊥ ![1, 1] :=
    PointedCone.isOutwardRidgeGenerator_bot_intRay (i₀ := 0) (Or.inl rfl)
  have hd0 : r0.coneDim = 1 := by have h := hg0.coneDim_add_one; simpa using h.symm
  have hd1 : r1.coneDim = 1 := by have h := hg1.coneDim_add_one; simpa using h.symm
  have hd2 : r2.coneDim = 1 := by have h := hg2.coneDim_add_one; simpa using h.symm
  have hrat : ∀ C ∈ standardTropLineFan2D.cones, C.IsRationalCone := fun C hC ↦ by
    rcases mem_cones_standardTropLineFan2D_iff.mp hC with rfl | rfl | rfl <;>
      exact PointedCone.isRationalCone_intRay _
  have hcdim : standardTropLineFan2D.complexDim = 1 := by
    rw [complexDim_def]
    refine le_antisymm (Finset.sup_le fun C hC ↦ ?_)
      (hd0 ▸ Finset.le_sup (f := PointedCone.coneDim)
        (mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl)))
    rcases mem_cones_standardTropLineFan2D_iff.mp hC with rfl | rfl | rfl <;>
      simp [r0, r1, r2, hd0, hd1, hd2]
  have hne01 : r0 ≠ r1 := fun h ↦ by
    have hm : (![-1, 0] : Fin 2 → ℝ) ∈ r1 :=
      h ▸ mem_intRay_neg_e0_iff.mpr ⟨by norm_num, rfl⟩
    have h0 := (mem_intRay_neg_e1_iff.mp hm).1; norm_num at h0
  have hne02 : r0 ≠ r2 := fun h ↦ by
    have hm : (![-1, 0] : Fin 2 → ℝ) ∈ r2 :=
      h ▸ mem_intRay_neg_e0_iff.mpr ⟨by norm_num, rfl⟩
    have h0 := (mem_intRay_diag_iff.mp hm).1; norm_num at h0
  have hne12 : r1 ≠ r2 := fun h ↦ by
    have hm : (![1, 1] : Fin 2 → ℝ) ∈ r1 :=
      h.symm ▸ mem_intRay_diag_iff.mpr ⟨by norm_num, rfl⟩
    have h0 := (mem_intRay_neg_e1_iff.mp hm).1; norm_num at h0
  have hinf01 : r0 ⊓ r1 = ⊥ :=
    le_bot_iff.mp fun x ⟨hx, hy⟩ ↦ (Submodule.mem_bot _).mpr <| by
      ext i; fin_cases i
      · exact (mem_intRay_neg_e1_iff.mp hy).1
      · exact (mem_intRay_neg_e0_iff.mp hx).2
  have hinf02 : r0 ⊓ r2 = ⊥ :=
    le_bot_iff.mp fun x ⟨hx, hy⟩ ↦ (Submodule.mem_bot _).mpr <| by
      rcases mem_intRay_neg_e0_iff.mp hx with ⟨hx0, hx1⟩
      rcases mem_intRay_diag_iff.mp hy with ⟨hy0, hy01⟩
      ext i; fin_cases i <;> dsimp <;> linarith
  have hinf12 : r1 ⊓ r2 = ⊥ :=
    le_bot_iff.mp fun x ⟨hx, hy⟩ ↦ (Submodule.mem_bot _).mpr <| by
      rcases mem_intRay_neg_e1_iff.mp hx with ⟨hx0, hx1⟩
      rcases mem_intRay_diag_iff.mp hy with ⟨hy0, hy01⟩
      ext i; fin_cases i <;> dsimp <;> linarith
  refine ⟨fun C hC ↦ ⟨hrat C hC, Nat.zero_lt_one, ?_⟩,
    (isPolyhedralQuasifan_iff_inf_isFaceOf_of_isRationalCone hrat).mpr
      fun C₁ h₁ C₂ h₂ ↦ ?_, ?_⟩
  · rw [hcdim]
    rcases mem_cones_standardTropLineFan2D_iff.mp hC with rfl | rfl | rfl <;> assumption
  · rcases mem_cones_standardTropLineFan2D_iff.mp h₁ with rfl | rfl | rfl <;>
      rcases mem_cones_standardTropLineFan2D_iff.mp h₂ with rfl | rfl | rfl <;>
      [simp; exact hinf01 ▸ hg0.isFaceOf; exact hinf02 ▸ hg0.isFaceOf;
        exact (inf_comm r1 r0 ▸ hinf01) ▸ hg1.isFaceOf; simp; exact hinf12 ▸ hg1.isFaceOf;
        exact (inf_comm r2 r0 ▸ hinf02) ▸ hg2.isFaceOf;
        exact (inf_comm r2 r1 ▸ hinf12) ▸ hg2.isFaceOf; simp]
  · rintro τ ⟨σ, hσ, _, hdimτ⟩
    have hσdim : σ.coneDim = 1 := by
      rcases mem_cones_standardTropLineFan2D_iff.mp hσ with rfl | rfl | rfl <;> assumption
    have hτ0 : τ = ⊥ := PointedCone.eq_bot_of_coneDim_eq_zero (by omega); subst hτ0
    rw [isBalancedAtRidge_iff_exists (fun C hC ↦ hrat C (mem_incidentRidgeFacets_iff.mp hC).1)]
    let vAssign : PointedCone ℝ (Fin 2 → ℝ) → (Fin 2 → ℤ) :=
      fun C ↦ if C = r0 then ![-1, 0] else if C = r1 then ![0, -1] else ![1, 1]
    have hinc : standardTropLineFan2D.incidentRidgeFacets ⊥ = {r0, r1, r2} := by
      ext C
      rw [mem_incidentRidgeFacets_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        mem_cones_standardTropLineFan2D_iff]
      refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, ?_⟩⟩
      rcases hC with rfl | rfl | rfl <;>
        [exact ⟨hg0.isFaceOf, by simp [hd0]⟩; exact ⟨hg1.isFaceOf, by simp [hd1]⟩;
          exact ⟨hg2.isFaceOf, by simp [hd2]⟩]
    refine ⟨vAssign, fun C hC ↦ ?_, ?_⟩
    · rw [hinc] at hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · simpa [vAssign] using hg0
      · rcases Finset.mem_insert.mp hC' with rfl | hC''
        · simpa [vAssign, hne01.symm] using hg1
        · rw [Finset.mem_singleton.mp hC'']; simpa [vAssign, hne02.symm, hne12.symm] using hg2
    · rw [hinc, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton]
      have hsum0 : standardTropLineFan2D.weight r0 • vAssign r0 +
          (standardTropLineFan2D.weight r1 • vAssign r1 +
            standardTropLineFan2D.weight r2 • vAssign r2) = 0 := by
        ext i; fin_cases i <;> simp [vAssign, hne01.symm, hne02.symm, hne12.symm]
      rw [hsum0, intVecToReal_zero]; exact Submodule.zero_mem _

/-- Unbalanced single-ray rational fan in $\mathbb{R}^2$ consisting solely of $\mathbb{R}_{\ge 0}
(1, 1)$ with weight $1$. -/
def unbalancedSingleRayFan2D : WeightedConeComplex 2 where
  cones := {PointedCone.intRay ![1, 1]}
  weight := fun _ ↦ 1

/-- Every cone has weight $1$ in `unbalancedSingleRayFan2D`. -/
@[simp] lemma weight_unbalancedSingleRayFan2D (C : PointedCone ℝ (Fin 2 → ℝ)) :
    unbalancedSingleRayFan2D.weight C = 1 := rfl

/-- Non-tautology witness: `unbalancedSingleRayFan2D` fails `IsBalancedRationalFan` because its
ridge tension at the origin is $(1, 1) \ne (0, 0)$. -/
theorem not_isBalancedRationalFan_unbalancedSingleRayFan2D :
    ¬ unbalancedSingleRayFan2D.IsBalancedRationalFan := by
  intro hF
  let r2 := PointedCone.intRay (![1, 1] : Fin 2 → ℤ)
  have hg2 : r2.IsOutwardRidgeGenerator ⊥ ![1, 1] :=
    PointedCone.isOutwardRidgeGenerator_bot_intRay (i₀ := 0) (Or.inl rfl)
  have hr2 : r2 ∈ unbalancedSingleRayFan2D.cones := Finset.mem_singleton_self r2
  have hbal := hF.isBalancedAtRidge ⟨r2, hr2, hg2.isFaceOf, hg2.coneDim_add_one⟩
  have hinc : unbalancedSingleRayFan2D.incidentRidgeFacets ⊥ = {r2} := by
    ext C; rw [mem_incidentRidgeFacets_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.mem_singleton.mp h.1,
      fun h ↦ ⟨h ▸ hr2, h ▸ hg2.isFaceOf, h ▸ hg2.coneDim_add_one⟩⟩
  have hmem := hbal (fun _ ↦ ![1, 1]) (fun C hC ↦ by
    rw [hinc, Finset.mem_singleton] at hC; exact hC ▸ hg2)
  rw [hinc, Finset.sum_singleton, weight_unbalancedSingleRayFan2D, one_smul,
    PointedCone.coneSpan_bot, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0; simp at h0

/-- Positive witness for `WeightedConeComplex.IsBalancedRationalFan` on $\mathbb{R}^2$. -/
theorem exists_isBalancedRationalFan_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (F : WeightedConeComplex 2),
      F.cones.Nonempty ∧ F.IsBalancedRationalFan :=
  ⟨inferInstance, standardTropLineFan2D, ⟨PointedCone.intRay ![-1, 0],
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl)⟩,
    isBalancedRationalFan_standardTropLineFan2D⟩

/-- Negative witness for `WeightedConeComplex.IsBalancedRationalFan` on $\mathbb{R}^2$. -/
theorem exists_not_isBalancedRationalFan_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (F : WeightedConeComplex 2),
      F.cones.Nonempty ∧ ¬ F.IsBalancedRationalFan :=
  ⟨inferInstance, unbalancedSingleRayFan2D,
    ⟨PointedCone.intRay ![1, 1], Finset.mem_singleton_self _⟩,
    not_isBalancedRationalFan_unbalancedSingleRayFan2D⟩

end WeightedConeComplex
