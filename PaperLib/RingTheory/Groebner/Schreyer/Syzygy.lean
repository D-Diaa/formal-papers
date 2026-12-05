module

public import PaperLib.RingTheory.Groebner.Schreyer.Buchberger

/-!
# Module Block Elimination, Schreyer's Syzygy Theorem, and Separation Witnesses

Block elimination orders for free polynomial modules (`MonomialOrder.blockElimEquiv`) and module
homomorphism preimages/kernels via graph submodules (`MonomialOrder.moduleGraphSubmodule`), the
induced Schreyer module monomial order (`MonomialOrder.SchreyerSyn`, `MonomialOrder.schreyerEquiv`),
Schreyer's syzygy theorem (`MonomialOrder.isModuleGroebnerBasis_schreyerSyzygySet`,
`MonomialOrder.ker_linearCombination_eq_span_schreyerSyzygySet`), and concrete positive/negative
separation witnesses for `IsModuleMonomialOrder` and `IsModuleGroebnerBasis`.

## Main declarations

- `MonomialOrder.blockElimEquiv`, `MonomialOrder.isModuleMonomialOrder_blockElimEquiv`,
  `MonomialOrder.IsModuleGroebnerBasis.comap_inr_blockElimEquiv`,
  `MonomialOrder.moduleGraphSubmodule`, `MonomialOrder.mem_moduleGraphSubmodule_iff`,
  `MonomialOrder.comap_inr_moduleGraphSubmodule`,
  `MonomialOrder.IsModuleGroebnerBasis.comap_of_moduleGraphSubmodule`,
  `MonomialOrder.IsModuleGroebnerBasis.comap_eq_span_of_moduleGraphSubmodule`,
  `MonomialOrder.IsModuleGroebnerBasis.ker_eq_span_of_moduleGraphSubmodule`: module block
  elimination for homomorphism preimages and kernels.
- `MonomialOrder.schreyerEmbed`, `MonomialOrder.SchreyerSyn`, `MonomialOrder.schreyerEquiv`,
  `MonomialOrder.isModuleMonomialOrder_schreyerEquiv`: induced Schreyer module monomial order.
- `MonomialOrder.exists_linearCombination_moduleSVector`, `MonomialOrder.schreyerQuot`,
  `MonomialOrder.schreyerSyzygy`, `MonomialOrder.schreyerSyzygy_mem_ker`,
  `MonomialOrder.moduleDegree_schreyerSyzygy`, `MonomialOrder.moduleLeadingCoeff_schreyerSyzygy`,
  `MonomialOrder.schreyerSyzygySet`, `MonomialOrder.isModuleGroebnerBasis_schreyerSyzygySet`,
  `MonomialOrder.ker_linearCombination_eq_span_schreyerSyzygySet`: Schreyer's syzygy theorem.
- `MonomialOrder.exists_nontrivial_isModuleMonomialOrder`,
  `MonomialOrder.exists_nontrivial_not_isModuleMonomialOrder`,
  `MonomialOrder.exists_nontrivial_isModuleGroebnerBasis`,
  `MonomialOrder.exists_nontrivial_not_isModuleGroebnerBasis`: separation witnesses.
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial OrderDual Finsupp Submodule

local macro "Poly" s:term:arg r:term:arg : term => `(MvPolynomial $s $r)

section BlockElimination
variable {σ ι κ R Λ_F Λ_E : Type*}

/-- Block elimination equivalence placing `Sum.inl u` strictly above `Sum.inr k`. -/
def blockElimEquiv (μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F) (μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E) :
    ((σ →₀ ℕ) × (ι ⊕ κ)) ≃ (Λ_E ⊕ₗ Λ_F) where
  toFun p := p.2.elim (fun u ↦ toLex (Sum.inr (μ_F (p.1, u)))) (fun k ↦ toLex (Sum.inl (μ_E (p.1,
    k))))
  invFun q := (ofLex q).elim (fun x ↦ ((μ_E.symm x).1, Sum.inr (μ_E.symm x).2)) (fun y ↦ ((μ_F.symm
    y).1, Sum.inl (μ_F.symm y).2))
  left_inv := by rintro ⟨α, u | k⟩ <;> simp
  right_inv q := by rw [← toLex_ofLex q]; rcases ofLex q with x | y <;> simp

/-- Action of `blockElimEquiv` on the left block `Sum.inl u`. -/
@[simp, grind =] lemma blockElimEquiv_apply_inl (μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F) (μ_E : ((σ →₀ ℕ) × κ)
    ≃ Λ_E) (α : σ →₀ ℕ) (u : ι) : blockElimEquiv μ_F μ_E (α, Sum.inl u) = toLex (Sum.inr (μ_F (α,
    u))) := rfl

/-- Action of `blockElimEquiv` on the right block `Sum.inr k`. -/
@[simp, grind =] lemma blockElimEquiv_apply_inr (μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F) (μ_E : ((σ →₀ ℕ) × κ)
    ≃ Λ_E) (β : σ →₀ ℕ) (k : κ) : blockElimEquiv μ_F μ_E (β, Sum.inr k) = toLex (Sum.inl (μ_E (β,
    k))) := rfl

/-- Every module monomial in the `Sum.inr` block lies strictly below every module monomial in the
`Sum.inl` block under `blockElimEquiv`. -/
lemma blockElimEquiv_inr_lt_inl [LinearOrder Λ_F] [LinearOrder Λ_E] (μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F)
    (μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E) (β : σ →₀ ℕ) (k : κ) (α : σ →₀ ℕ) (u : ι) : blockElimEquiv μ_F μ_E
    (β, Sum.inr k) < blockElimEquiv μ_F μ_E (α, Sum.inl u) := Sum.Lex.sep _ _

/-- If `μ_F` and `μ_E` are module monomial orders, so is `blockElimEquiv μ_F μ_E`. -/
theorem isModuleMonomialOrder_blockElimEquiv [LinearOrder Λ_F] [LinearOrder Λ_E] {μ_F : ((σ →₀ ℕ) ×
    ι) ≃ Λ_F} {μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E} (hF : IsModuleMonomialOrder μ_F) (hE :
    IsModuleMonomialOrder μ_E) : IsModuleMonomialOrder (blockElimEquiv μ_F μ_E) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, u | k⟩ γ
    · exact Sum.Lex.inr_le_inr_iff.2 (hF.le_add (α, u) γ)
    · exact Sum.Lex.inl_le_inl_iff.2 (hE.le_add (α, k) γ)
  · rintro ⟨α₁, u₁ | k₁⟩ ⟨α₂, u₂ | k₂⟩ γ h
    · exact Sum.Lex.inr_le_inr_iff.2 (hF.add_le_add_right γ (Sum.Lex.inr_le_inr_iff.1 h))
    · exact absurd h (not_le_of_gt (Sum.Lex.sep _ _))
    · exact le_of_lt (Sum.Lex.sep _ _)
    · exact Sum.Lex.inl_le_inl_iff.2 (hE.add_le_add_right γ (Sum.Lex.inl_le_inl_iff.1 h))

private noncomputable abbrev inlMod (σ ι κ R : Type*) [CommSemiring R] : (ι →₀ Poly σ R) →ₗ[Poly σ
    R] ((ι ⊕ κ) →₀ Poly σ R) := lmapDomain (Poly σ R) (Poly σ R) Sum.inl

private noncomputable abbrev inrMod (σ ι κ R : Type*) [CommSemiring R] : (κ →₀ Poly σ R) →ₗ[Poly σ
    R] ((ι ⊕ κ) →₀ Poly σ R) := lmapDomain (Poly σ R) (Poly σ R) Sum.inr

private noncomputable abbrev sndMod (σ ι κ R : Type*) [CommSemiring R] : ((ι ⊕ κ) →₀ MvPolynomial σ
    R) →ₗ[Poly σ R] (κ →₀ Poly σ R) := (LinearMap.snd (Poly σ R) (ι →₀ Poly σ R) (κ →₀ Poly σ
    R)).comp (sumFinsuppLEquivProdFinsupp (Poly σ R)).toLinearMap

section SemiringElim
variable [CommSemiring R] [LinearOrder Λ_F] [LinearOrder Λ_E] {μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F} {μ_E :
    ((σ →₀ ℕ) × κ) ≃ Λ_E}

private lemma inrMod_apply_inr (h : κ →₀ Poly σ R) (k : κ) : inrMod σ ι κ R h (Sum.inr k) = h k :=
    mapDomain_apply_of_injective Sum.inr_injective h k

private lemma inrMod_apply_inl (h : κ →₀ Poly σ R) (u : ι) : inrMod σ ι κ R h (Sum.inl u) = 0 :=
  mapDomain_of_notMem_range h _ (by rintro ⟨k, hk⟩; cases hk)

private lemma inlMod_apply_inl (w : ι →₀ Poly σ R) (u : ι) : inlMod σ ι κ R w (Sum.inl u) = w u :=
    mapDomain_apply_of_injective Sum.inl_injective w u

private lemma inlMod_apply_inr (w : ι →₀ Poly σ R) (k : κ) : inlMod σ ι κ R w (Sum.inr k) = 0 :=
  mapDomain_of_notMem_range w _ (by rintro ⟨u, hu⟩; cases hu)

private lemma sndMod_inrMod (h : κ →₀ Poly σ R) : sndMod σ ι κ R (inrMod σ ι κ R h) = h := by
  ext k α; change (inrMod σ ι κ R h (Sum.inr k)).coeff α = (h k).coeff α; rw [inrMod_apply_inr]

private lemma lt_inrMod (h : κ →₀ Poly σ R) : moduleLeadingTerm (blockElimEquiv μ_F μ_E) (inrMod σ
    ι κ R h) = inrMod σ ι κ R (moduleLeadingTerm μ_E h) := by
  rcases eq_or_ne h 0 with rfl | hh; · simp
  have hinr0 : inrMod σ ι κ R h ≠ 0 := fun h0 ↦ hh
    (by rw [← sndMod_inrMod (ι := ι) h, h0, map_zero])
  have hdeg : moduleDegree (blockElimEquiv μ_F μ_E) hinr0 = ((moduleDegree μ_E hh).1, Sum.inr
    (moduleDegree μ_E hh).2) := by
    rw [moduleDegree_eq_iff]; refine ⟨?_, ?_⟩
    · rw [mem_moduleSupport_iff, moduleCoeff_def, inrMod_apply_inr]
      exact mem_moduleSupport_iff.1 (moduleDegree_mem_moduleSupport hh)
    · rintro ⟨α, u | k⟩ hmem
      · rw [mem_moduleSupport_iff, moduleCoeff_def, inrMod_apply_inl] at hmem; simp at hmem
      · have hmem' : (α, k) ∈ moduleSupport h := mem_moduleSupport_iff.2 (by
          rw [mem_moduleSupport_iff, moduleCoeff_def, inrMod_apply_inr] at hmem; exact hmem)
        exact Sum.Lex.inl_le_inl_iff.2 (le_apply_moduleDegree hh hmem')
  rw [moduleLeadingTerm_of_ne_zero hinr0, moduleLeadingTerm_of_ne_zero hh, hdeg,
    moduleLeadingCoeff_of_ne_zero hinr0, hdeg, moduleCoeff_def, inrMod_apply_inr, ←
    moduleCoeff_def, ← moduleLeadingCoeff_of_ne_zero hh, moduleMonomial_def, moduleMonomial_def,
    lmapDomain_apply, mapDomain_single]

/-- **General module block elimination** along `Sum.inr` under `blockElimEquiv μ_F μ_E`. -/
theorem IsModuleGroebnerBasis.comap_inr_blockElimEquiv {G : Set ((ι ⊕ κ) →₀ MvPolynomial σ R)} {N :
    Submodule (MvPolynomial σ R) ((ι ⊕ κ) →₀ MvPolynomial σ R)} (hG : IsModuleGroebnerBasis
    (blockElimEquiv μ_F μ_E) G N) : IsModuleGroebnerBasis μ_E (lmapDomain (MvPolynomial σ R)
    (MvPolynomial σ R) Sum.inr ⁻¹' G) (N.comap (lmapDomain (MvPolynomial σ R) (MvPolynomial σ R)
    Sum.inr)) := by
  change IsModuleGroebnerBasis μ_E (inrMod σ ι κ R ⁻¹' G) (N.comap (inrMod σ ι κ R))
  refine isModuleGroebnerBasis_iff.2
    ⟨fun g hg ↦ hG.subset hg, le_antisymm ?_ (span_mono (Set.image_mono fun g hg ↦ hG.subset hg))⟩
  have hproj : Submodule.map (sndMod σ ι κ R) (span (Poly σ R) (moduleLeadingTerm (blockElimEquiv
    μ_F μ_E) '' G)) ≤ span (Poly σ R) (moduleLeadingTerm μ_E '' (inrMod σ ι κ R ⁻¹' G)) := by
    rw [map_span, span_le, ← Set.image_comp, Set.image_subset_iff]; intro g hgG
    rw [Set.mem_preimage, SetLike.mem_coe, Function.comp_apply]
    rcases eq_or_ne g 0 with rfl | hg0; · simp
    rcases hdeg : (moduleDegree (blockElimEquiv μ_F μ_E) hg0).2 with u | k
    · rw [moduleLeadingTerm_of_ne_zero hg0]
      have h0 : sndMod σ ι κ R (moduleMonomial (moduleDegree (blockElimEquiv μ_F μ_E) hg0)
        (moduleLeadingCoeff (blockElimEquiv μ_F μ_E) g)) = 0 := by
        ext k' α
        change (moduleMonomial (moduleDegree (blockElimEquiv μ_F μ_E) hg0) (moduleLeadingCoeff
          (blockElimEquiv μ_F μ_E) g) (Sum.inr k')).coeff α = 0; simp [moduleMonomial_def, hdeg]
      rw [h0]; exact zero_mem _
    · have h_inr : inrMod σ ι κ R (sndMod σ ι κ R g) = g := by
        ext (u' | k') α
        · rw [inrMod_apply_inl]; change (0 : Poly σ R).coeff α = _
          simp only [AddMonoidAlgebra.coeff_zero]
          symm; by_contra hne
          have hmem : (α, Sum.inl u') ∈ moduleSupport g := mem_moduleSupport_iff.2 hne
          have hle := le_apply_moduleDegree (μ := blockElimEquiv μ_F μ_E) hg0 hmem
          rcases hp : moduleDegree (blockElimEquiv μ_F μ_E) hg0 with ⟨β, s⟩
          rw [hp] at hdeg hle; subst hdeg
          exact not_lt_of_ge hle (blockElimEquiv_inr_lt_inl μ_F μ_E β k α u')
        · rw [inrMod_apply_inr]; rfl
      have hmem_pre : sndMod σ ι κ R g ∈ inrMod σ ι κ R ⁻¹' G := by
        simpa only [Set.mem_preimage, h_inr] using hgG
      rw [← h_inr, lt_inrMod, sndMod_inrMod]; exact subset_span ⟨sndMod σ ι κ R g, hmem_pre, rfl⟩
  rw [span_le, Set.image_subset_iff]; intro h hh
  have hmem : moduleLeadingTerm (blockElimEquiv μ_F μ_E) (inrMod σ ι κ R h) ∈ span (Poly σ R)
    (moduleLeadingTerm (blockElimEquiv μ_F μ_E) '' G) := hG.span_leadingTerm_image ▸ subset_span
    ⟨inrMod σ ι κ R h,
    hh, rfl⟩; have himg := hproj (mem_map_of_mem hmem)
  rw [lt_inrMod, sndMod_inrMod] at himg; exact himg
end SemiringElim

section GraphElim
variable [CommRing R]

/-- Graph submodule `Γ(φ, M)` generated by `inl (φ e_j) - inr e_j` and `inl '' M`. -/
noncomputable def moduleGraphSubmodule (φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀
    MvPolynomial σ R)) (M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)) : Submodule
    (MvPolynomial σ R) ((ι ⊕ κ) →₀ MvPolynomial σ R) := span (MvPolynomial σ R) (Set.range fun j :
    κ ↦ lmapDomain (MvPolynomial σ R) (MvPolynomial σ R) Sum.inl (φ (single j 1)) - single (Sum.inr
    j) 1) ⊔ M.map (lmapDomain (MvPolynomial σ R) (MvPolynomial σ R) Sum.inl)

/-- Definitional unfolding of `MonomialOrder.moduleGraphSubmodule`. -/
lemma moduleGraphSubmodule_def (φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial
    σ R)) (M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)) : moduleGraphSubmodule φ M =
    span (MvPolynomial σ R) (Set.range fun j : κ ↦ lmapDomain (MvPolynomial σ R) (MvPolynomial σ R)
    Sum.inl (φ (single j 1)) - single (Sum.inr j) 1) ⊔ M.map (lmapDomain (MvPolynomial σ R)
    (MvPolynomial σ R) Sum.inl) := rfl

/-- Exact membership characterization of `moduleGraphSubmodule φ M`. -/
theorem mem_moduleGraphSubmodule_iff (φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀
    MvPolynomial σ R)) (M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)) (z : (ι ⊕ κ) →₀
    MvPolynomial σ R) : z ∈ moduleGraphSubmodule φ M ↔ (sumFinsuppLEquivProdFinsupp (MvPolynomial σ
    R) z).1 + φ ((sumFinsuppLEquivProdFinsupp (MvPolynomial σ R) z).2) ∈ M := by
  let e := sumFinsuppLEquivProdFinsupp (M := Poly σ R) (Poly σ R) (α := ι) (β := κ)
  let Ψ : ((ι ⊕ κ) →₀ Poly σ R) →ₗ[Poly σ R] (ι →₀ Poly σ R) := (LinearMap.fst (Poly σ R) (ι →₀
    Poly σ R) (κ →₀ Poly σ R) + φ.comp (LinearMap.snd (Poly σ R) (ι →₀ Poly σ R) (κ →₀ Poly σ
    R))).comp e.toLinearMap
  have hΨ_inl (w : ι →₀ Poly σ R) : Ψ (inlMod σ ι κ R w) = w := by
    change (e (inlMod σ ι κ R w)).1 + φ (e (inlMod σ ι κ R w)).2 = w
    rw [show (e (inlMod σ ι κ R w)).1 = w from Finsupp.ext fun u ↦ inlMod_apply_inl w u, show (e
      (inlMod σ ι κ R w)).2 = 0 from Finsupp.ext fun k ↦ inlMod_apply_inr w k, map_zero, add_zero]
  have hΨ_inr (j : κ) : Ψ (single (Sum.inr j) (1 : Poly σ R)) = φ (single j 1) := by
    change (e (single (Sum.inr j) 1)).1 + φ (e (single (Sum.inr j) 1)).2 = _
    rw [show (e (single (Sum.inr j) 1)).1 = 0 from Finsupp.ext fun _ ↦ by simp [e],
      show (e (single (Sum.inr j) 1)).2 = single j 1 from Finsupp.ext fun _ ↦ by simp [e], zero_add]
  change z ∈ moduleGraphSubmodule φ M ↔ z ∈ M.comap Ψ
  have hle : moduleGraphSubmodule φ M ≤ M.comap Ψ := sup_le (span_le.2 ?_) ?_
  · refine ⟨fun hz ↦ hle hz, fun hz ↦ ?_⟩
    classical
    set w := (e z).1; set h := (e z).2
    have h_eq : h = ∑ j ∈ h.support, h j • single j (1 : Poly σ R) := by
      conv_lhs => rw [← Finsupp.sum_single h]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_single, smul_eq_mul, mul_one]
    have hz_eq : z = inlMod σ ι κ R (w + φ h) - ∑ j ∈ h.support, h j • (inlMod σ ι κ R (φ (single j
      1)) - single (Sum.inr j) 1) := by
      have hφ_eq : inlMod σ ι κ R (φ h) = ∑ j ∈ h.support, h j • inlMod σ ι κ R (φ (single j 1)) :=
        by
        conv_lhs => rw [h_eq]
        rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul]
      simp_rw [smul_sub]
      rw [map_add, hφ_eq, Finset.sum_sub_distrib, sub_sub_eq_add_sub, add_right_comm,
        add_sub_cancel_right]
      refine Finsupp.ext fun s ↦ ?_; rcases s with u | k
      · rw [Finsupp.add_apply, inlMod_apply_inl, Finset.sum_apply']; simp [w, e]
      · rw [Finsupp.add_apply, inlMod_apply_inr, zero_add, Finset.sum_apply']
        change z (Sum.inr k) = _; rw [show z (Sum.inr k) = h k from rfl]
        conv_lhs => rw [h_eq]; rw [Finset.sum_apply']
        exact Finset.sum_congr rfl fun j _ ↦ by simp [single_apply]
    rw [hz_eq]; exact sub_mem (mem_sup_right ⟨w + φ h, hz, rfl⟩) (Submodule.sum_mem _ fun j _ ↦
      smul_mem _ _ (mem_sup_left (subset_span ⟨j, rfl⟩)))
  · rintro _ ⟨j, rfl⟩; change Ψ (inlMod σ ι κ R (φ (single j 1)) - single (Sum.inr j) 1) ∈ M
    rw [map_sub, hΨ_inl, hΨ_inr, sub_self]; exact M.zero_mem
  · rintro _ ⟨m, hm, rfl⟩; change Ψ (inlMod σ ι κ R m) ∈ M; rwa [hΨ_inl]

/-- Preimage of `moduleGraphSubmodule φ M` under `Sum.inr` equals `M.comap φ`. -/
theorem comap_inr_moduleGraphSubmodule (φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀
    MvPolynomial σ R)) (M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)) :
    (moduleGraphSubmodule φ M).comap (lmapDomain (MvPolynomial σ R) (MvPolynomial σ R) Sum.inr) =
    M.comap φ := by
  ext h; rw [mem_comap, mem_moduleGraphSubmodule_iff, mem_comap]
  have h1 : (sumFinsuppLEquivProdFinsupp (Poly σ R) (inrMod σ ι κ R h)).1 = 0 := Finsupp.ext fun u
    ↦ inrMod_apply_inl h u
  have h2 : (sumFinsuppLEquivProdFinsupp (Poly σ R) (inrMod σ ι κ R h)).2 = h := Finsupp.ext fun k
    ↦ inrMod_apply_inr h k
  change (sumFinsuppLEquivProdFinsupp (Poly σ R) (inrMod σ ι κ R h)).1 + φ
    (sumFinsuppLEquivProdFinsupp (Poly σ R) (inrMod σ ι κ R h)).2 ∈ M ↔ φ h ∈ M
  rw [h1, h2, zero_add]

/-- **Block Elimination for Module Homomorphism Preimages.** -/
theorem IsModuleGroebnerBasis.comap_of_moduleGraphSubmodule [LinearOrder Λ_F] [LinearOrder Λ_E]
    {μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F} {μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E} {φ : (κ →₀ MvPolynomial σ R)
    →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial σ R)} {M : Submodule (MvPolynomial σ R) (ι →₀
    MvPolynomial σ R)} {G : Set ((ι ⊕ κ) →₀ MvPolynomial σ R)} (hG : IsModuleGroebnerBasis
    (blockElimEquiv μ_F μ_E) G (moduleGraphSubmodule φ M)) : IsModuleGroebnerBasis μ_E (lmapDomain
    (MvPolynomial σ R) (MvPolynomial σ R) Sum.inr ⁻¹' G) (M.comap φ) := by
  simpa only [comap_inr_moduleGraphSubmodule] using hG.comap_inr_blockElimEquiv

/-- In block elimination under a well-founded `μ_E`, the `κ`-restricted basis spans `M.comap φ`. -/
theorem IsModuleGroebnerBasis.comap_eq_span_of_moduleGraphSubmodule [LinearOrder Λ_F] [LinearOrder
    Λ_E] [WellFoundedLT Λ_E] {μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F} {μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E} (hE :
    IsModuleMonomialOrder μ_E) {φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial
    σ R)} {M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)} {G : Set ((ι ⊕ κ) →₀
    MvPolynomial σ R)} (hG : IsModuleGroebnerBasis (blockElimEquiv μ_F μ_E) G (moduleGraphSubmodule
    φ M)) : M.comap φ = span (MvPolynomial σ R) (lmapDomain (MvPolynomial σ R) (MvPolynomial σ R)
    Sum.inr ⁻¹' G) := (hG.comap_of_moduleGraphSubmodule).submodule_eq_span hE

/-- Block elimination of `moduleGraphSubmodule φ ⊥` spans `LinearMap.ker φ`. -/
theorem IsModuleGroebnerBasis.ker_eq_span_of_moduleGraphSubmodule [LinearOrder Λ_F] [LinearOrder
    Λ_E] [WellFoundedLT Λ_E] {μ_F : ((σ →₀ ℕ) × ι) ≃ Λ_F} {μ_E : ((σ →₀ ℕ) × κ) ≃ Λ_E} (hE :
    IsModuleMonomialOrder μ_E) {φ : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial
    σ R)} {G : Set ((ι ⊕ κ) →₀ MvPolynomial σ R)} (hG : IsModuleGroebnerBasis (blockElimEquiv μ_F
    μ_E) G (moduleGraphSubmodule φ ⊥)) : LinearMap.ker φ = span (MvPolynomial σ R) (lmapDomain
    (MvPolynomial σ R) (MvPolynomial σ R) Sum.inr ⁻¹' G) := by
  simpa only [LinearMap.ker] using hG.comap_eq_span_of_moduleGraphSubmodule hE
end GraphElim
end BlockElimination

section SchreyerOrder
variable {σ ι κ R Λ : Type*} [CommSemiring R] [LinearOrder Λ]

/-- Embedding of `(σ →₀ ℕ) × κ` into `Λ ×ₗ κᵒᵈ` via `toLex (μ (α_k + α, u_k), toDual k)`. -/
noncomputable def schreyerEmbed (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R}
    (hg0 : ∀ k, g k ≠ 0) (p : (σ →₀ ℕ) × κ) : Λ ×ₗ κᵒᵈ :=
  toLex (μ ((moduleDegree μ (hg0 p.2)).1 + p.1, (moduleDegree μ (hg0 p.2)).2), toDual p.2)

/-- Ordered target type for the Schreyer module monomial order inside `Λ ×ₗ κᵒᵈ`. -/
noncomputable def SchreyerSyn (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R}
    (hg0 : ∀ k, g k ≠ 0) := Set.range (schreyerEmbed μ hg0)

/-- Linear order on `SchreyerSyn μ hg0` inherited from `Λ ×ₗ κᵒᵈ`. -/
instance instLinearOrderSchreyerSyn [LinearOrder κ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ)
    {g : κ → ι →₀ MvPolynomial σ R} (hg0 : ∀ k, g k ≠ 0) :
    LinearOrder (SchreyerSyn μ hg0) := Subtype.instLinearOrder _

/-- Well-foundedness of `<` on `SchreyerSyn μ hg0` under `WellFoundedLT Λ` and `WellFoundedGT κ`. -/
instance instWellFoundedLTSchreyerSyn [WellFoundedLT Λ] [LinearOrder κ] [WellFoundedGT κ]
    (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R} (hg0 : ∀ k, g k ≠ 0) :
    WellFoundedLT (SchreyerSyn μ hg0) :=
  Subtype.wellFoundedLT _

/-- The **Schreyer equivalence** `((σ →₀ ℕ) × κ) ≃ SchreyerSyn μ hg0`. -/
noncomputable def schreyerEquiv (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R}
    (hg0 : ∀ k, g k ≠ 0) : ((σ →₀ ℕ) × κ) ≃ SchreyerSyn μ hg0 where
  toFun p := ⟨schreyerEmbed μ hg0 p, ⟨p, rfl⟩⟩
  invFun q := let k := ofDual (ofLex q.1).2; ((μ.symm (ofLex q.1).1).1 - (moduleDegree μ (hg0
    k)).1, k)
  left_inv := fun ⟨α, k⟩ ↦ by simp [schreyerEmbed, add_tsub_cancel_left]
  right_inv := by
    rintro ⟨_, ⟨⟨α, k⟩, rfl⟩⟩; exact Subtype.ext (by simp [schreyerEmbed, add_tsub_cancel_left])

/-- Underlying `Λ ×ₗ κᵒᵈ` value of `MonomialOrder.schreyerEquiv`. -/
@[simp, grind =] lemma schreyerEquiv_val_apply (μ : ((σ →₀ ℕ) × ι) ≃ Λ)
    {g : κ → ι →₀ MvPolynomial σ R} (hg0 : ∀ k, g k ≠ 0) (p : (σ →₀ ℕ) × κ) :
    (schreyerEquiv μ hg0 p).1 = schreyerEmbed μ hg0 p := rfl

/-- Inverse application formula for `MonomialOrder.schreyerEquiv`. -/
@[simp, grind =] lemma schreyerEquiv_symm_apply (μ : ((σ →₀ ℕ) × ι) ≃ Λ)
    {g : κ → ι →₀ MvPolynomial σ R} (hg0 : ∀ k, g k ≠ 0) (q : SchreyerSyn μ hg0) :
    (schreyerEquiv μ hg0).symm q = ((μ.symm (ofLex q.1).1).1 -
      (moduleDegree μ (hg0 (ofDual (ofLex q.1).2))).1, ofDual (ofLex q.1).2) := rfl

/-- Strict comparison under `schreyerEquiv μ hg0` compares shifted leading monomials under `μ`
first and breaks ties by the reverse order on `κ`. -/
lemma schreyerEquiv_lt_iff [LinearOrder κ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R}
    (hg0 : ∀ k, g k ≠ 0) {p₁ p₂ : (σ →₀ ℕ) × κ} : schreyerEquiv μ hg0 p₁ < schreyerEquiv μ hg0 p₂ ↔
    μ ((moduleDegree μ (hg0 p₁.2)).1 + p₁.1, (moduleDegree μ (hg0 p₁.2)).2) < μ ((moduleDegree μ
    (hg0 p₂.2)).1 + p₂.1, (moduleDegree μ (hg0 p₂.2)).2) ∨ μ ((moduleDegree μ (hg0 p₁.2)).1 + p₁.1,
    (moduleDegree μ (hg0 p₁.2)).2) = μ ((moduleDegree μ (hg0 p₂.2)).1 + p₂.1, (moduleDegree μ (hg0
    p₂.2)).2) ∧ p₂.2 < p₁.2 := by
  change schreyerEmbed μ hg0 p₁ < schreyerEmbed μ hg0 p₂ ↔ _
  simp [schreyerEmbed, Prod.Lex.toLex_lt_toLex]

/-- Weak comparison under `schreyerEquiv μ hg0` compares shifted leading monomials under `μ`
first and breaks ties by the reverse order on `κ`. -/
lemma schreyerEquiv_le_iff [LinearOrder κ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ) {g : κ → ι →₀ MvPolynomial σ R}
    (hg0 : ∀ k, g k ≠ 0) {p₁ p₂ : (σ →₀ ℕ) × κ} : schreyerEquiv μ hg0 p₁ ≤ schreyerEquiv μ hg0 p₂ ↔
    μ ((moduleDegree μ (hg0 p₁.2)).1 + p₁.1, (moduleDegree μ (hg0 p₁.2)).2) < μ ((moduleDegree μ
    (hg0 p₂.2)).1 + p₂.1, (moduleDegree μ (hg0 p₂.2)).2) ∨ μ ((moduleDegree μ (hg0 p₁.2)).1 + p₁.1,
    (moduleDegree μ (hg0 p₁.2)).2) = μ ((moduleDegree μ (hg0 p₂.2)).1 + p₂.1, (moduleDegree μ (hg0
    p₂.2)).2) ∧ p₂.2 ≤ p₁.2 := by
  change schreyerEmbed μ hg0 p₁ ≤ schreyerEmbed μ hg0 p₂ ↔ _
  simp [schreyerEmbed, Prod.Lex.toLex_le_toLex]

/-- `schreyerEquiv μ hg0` is a module monomial order whenever `μ` is. -/
theorem isModuleMonomialOrder_schreyerEquiv [LinearOrder κ] {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ :
    IsModuleMonomialOrder μ) {g : κ → ι →₀ MvPolynomial σ R} (hg0 : ∀ k, g k ≠ 0) :
    IsModuleMonomialOrder (schreyerEquiv μ hg0) := by
  refine ⟨fun p γ ↦ (schreyerEquiv_le_iff μ hg0).2 ?_, fun p₁ p₂ γ h ↦ (schreyerEquiv_le_iff μ
    hg0).2 ?_⟩
  · have hle : μ ((moduleDegree μ (hg0 p.2)).1 + p.1, (moduleDegree μ (hg0 p.2)).2) ≤ μ
      ((moduleDegree μ (hg0 p.2)).1 + (p.1 + γ), (moduleDegree μ (hg0 p.2)).2) := by
      rw [← add_assoc]; exact hμ.le_add _ γ
    exact (lt_or_eq_of_le hle).imp _root_.id fun heq ↦ ⟨heq, le_rfl⟩
  · rcases (schreyerEquiv_le_iff μ hg0).1 h with hlt | ⟨heq, hle⟩
    · exact Or.inl (by simpa only [add_assoc] using hμ.lt_add γ hlt)
    · have hinj := μ.injective heq
      exact Or.inr ⟨by rw [← add_assoc, ← add_assoc, (Prod.mk.inj hinj).1, (Prod.mk.inj hinj).2],
        hle⟩
end SchreyerOrder

section SchreyerSyzygyTheorem
variable {σ ι κ R Λ : Type*} [CommRing R] [LinearOrder Λ] [WellFoundedLT Λ] {μ : ((σ →₀ ℕ) × ι) ≃
    Λ} {M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)} {g : κ → ι →₀ MvPolynomial σ R}

/-- Indexed standard representation of `moduleSVector μ (g i) (g j)`. -/
theorem exists_linearCombination_moduleSVector (hμ : IsModuleMonomialOrder μ) (hg :
    IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) (i j : κ) : ∃ q : κ →₀
    MvPolynomial σ R, moduleSVector μ (g i) (g j) = linearCombination (MvPolynomial σ R) g q ∧ ∀ (k
    : κ) (γ : σ →₀ ℕ), γ ∈ (q k).support → (μ ((moduleDegree μ (hg0 k)).1 + γ, (moduleDegree μ (hg0
    k)).2) : WithBot Λ) ≤ moduleWithBotDegree μ (moduleSVector μ (g i) (g j)) := by
  classical
  obtain ⟨q_set, hlin, hdeg⟩ :=
    (isModuleRemainder_iff.1 (hg.isModuleRemainder_sVector_zero hμ ⟨i, rfl⟩ ⟨j, rfl⟩)).1
  let e : Set.range g → κ := fun b ↦ b.2.choose
  have he_spec (b : Set.range g) : g (e b) = b.1 := b.2.choose_spec
  have he_inj : Function.Injective e := fun b₁ b₂ h ↦ Subtype.ext ((he_spec b₁).symm.trans
    ((congrArg g h).trans (he_spec b₂))); refine ⟨q_set.mapDomain e, ?_, ?_⟩
  · rw [linearCombination_mapDomain, show g ∘ e = Subtype.val from funext he_spec]
    simpa only [add_zero] using hlin
  · intro k γ hγ; by_cases hk : k ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hk; rw [mapDomain_apply_of_injective he_inj] at hγ
      have hb0 : (b : ι →₀ Poly σ R) ≠ 0 := he_spec b ▸ hg0 (e b)
      rw [moduleDegree_congr (he_spec b) (hg0 (e b)) hb0]; exact hdeg b γ hγ hb0
    · rw [mapDomain_of_notMem_range q_set k hk] at hγ; simp at hγ

/-- Chosen standard-representation quotient for `moduleSVector μ (g i) (g j)`. -/
noncomputable def schreyerQuot (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) (i j : κ) : κ →₀ MvPolynomial σ R :=
    (exists_linearCombination_moduleSVector hμ hg hg0 i j).choose

/-- The **Schreyer syzygy** `τ_{i,j} : κ →₀ MvPolynomial σ R`. -/
noncomputable def schreyerSyzygy (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) (i j : κ) : κ →₀ MvPolynomial σ R := @ite _
    ((moduleDegree μ (hg0 i)).2 = (moduleDegree μ (hg0 j)).2) (Classical.dec _) (moduleMonomial
    ((moduleDegree μ (hg0 j)).1 - (moduleDegree μ (hg0 i)).1, i) (moduleLeadingCoeff μ (g j)) -
    moduleMonomial ((moduleDegree μ (hg0 i)).1 - (moduleDegree μ (hg0 j)).1, j) (moduleLeadingCoeff
    μ (g i)) - schreyerQuot hμ hg hg0 i j) 0

/-- Definitional unfolding of `MonomialOrder.schreyerSyzygy`. -/
lemma schreyerSyzygy_def (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ (Set.range g)
    M) (hg0 : ∀ k, g k ≠ 0) (i j : κ) : schreyerSyzygy hμ hg hg0 i j = @ite _ ((moduleDegree μ (hg0
    i)).2 = (moduleDegree μ (hg0 j)).2) (Classical.dec _) (moduleMonomial ((moduleDegree μ (hg0
    j)).1 - (moduleDegree μ (hg0 i)).1, i) (moduleLeadingCoeff μ (g j)) - moduleMonomial
    ((moduleDegree μ (hg0 i)).1 - (moduleDegree μ (hg0 j)).1, j) (moduleLeadingCoeff μ (g i)) -
    schreyerQuot hμ hg hg0 i j) 0 := rfl

/-- Every Schreyer syzygy lies in the kernel of `linearCombination _ g`. -/
theorem schreyerSyzygy_mem_ker (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) (i j : κ) : schreyerSyzygy hμ hg hg0 i j ∈ LinearMap.ker
    (linearCombination (MvPolynomial σ R) g) := by
  rw [LinearMap.mem_ker, schreyerSyzygy_def]
  by_cases hu : (moduleDegree μ (hg0 i)).2 = (moduleDegree μ (hg0 j)).2
  · simp only [hu, ↓reduceIte, map_sub, moduleMonomial_def, linearCombination_single]
    change _ - _ - linearCombination (Poly σ R) g
      (exists_linearCombination_moduleSVector hμ hg hg0 i j).choose = 0
    rw [← (exists_linearCombination_moduleSVector hμ hg hg0 i j).choose_spec.1, moduleSVector_of_eq
      (hg0 i) (hg0 j) hu, sub_self]
  · simp [hu]

private lemma syzygy_eq_sub_tail (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hu : (moduleDegree μ (hg0 i)).2 =
    (moduleDegree μ (hg0 j)).2) : schreyerSyzygy hμ hg hg0 i j = moduleMonomial ((moduleDegree μ
    (hg0 j)).1 - (moduleDegree μ (hg0 i)).1, i) (moduleLeadingCoeff μ (g j)) - (moduleMonomial
    ((moduleDegree μ (hg0 i)).1 - (moduleDegree μ (hg0 j)).1, j) (moduleLeadingCoeff μ (g i)) +
    schreyerQuot hμ hg hg0 i j) := by simp [schreyerSyzygy_def, hu, sub_sub]

variable [LinearOrder κ]

private lemma syzygy_tail_lt (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hij : i < j) (hu : (moduleDegree μ (hg0 i)).2
    = (moduleDegree μ (hg0 j)).2) : moduleWithBotDegree (schreyerEquiv μ hg0) (moduleMonomial
    ((moduleDegree μ (hg0 i)).1 - (moduleDegree μ (hg0 j)).1, j) (moduleLeadingCoeff μ (g i)) +
    schreyerQuot hμ hg hg0 i j) < (schreyerEquiv μ hg0 ((moduleDegree μ (hg0 j)).1 - (moduleDegree
    μ (hg0 i)).1, i) : WithBot (SchreyerSyn μ hg0)) := by
  refine (moduleWithBotDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (moduleWithBotDegree_moduleMonomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 ?_)
    rw [schreyerEquiv_lt_iff]; refine Or.inr ⟨?_, hij⟩
    have hα : (moduleDegree μ (hg0 j)).1 + ((moduleDegree μ (hg0 i)).1 - (moduleDegree μ (hg0
      j)).1) = (moduleDegree μ (hg0 i)).1 + ((moduleDegree μ (hg0 j)).1 - (moduleDegree μ (hg0
      i)).1) := by
      ext x; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
    rw [hα, hu]
  · rw [moduleWithBotDegree_def]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun p hp ↦ WithBot.coe_lt_coe.2 ?_
    rw [schreyerEquiv_lt_iff]; refine Or.inl ?_
    have hsupp : p.1 ∈ (schreyerQuot hμ hg hg0 i j p.2).support := MvPolynomial.mem_support_iff.2
      (mem_moduleSupport_iff.1 hp)
    have hlt := ((exists_linearCombination_moduleSVector hμ hg hg0 i j).choose_spec.2 p.2 p.1
      hsupp).trans_lt (moduleWithBotDegree_moduleSVector_lt hμ (hg0 i) (hg0 j) hu)
    have hsup : (moduleDegree μ (hg0 i)).1 ⊔ (moduleDegree μ (hg0 j)).1 = (moduleDegree μ (hg0
      i)).1 + ((moduleDegree μ (hg0 j)).1 - (moduleDegree μ (hg0 i)).1) := by
      ext x; simp only [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.tsub_apply]; omega
    rw [hsup] at hlt; exact WithBot.coe_lt_coe.1 hlt

/-- For `i < j` with matching leading basis index, `schreyerSyzygy hμ hg hg0 i j ≠ 0`. -/
theorem schreyerSyzygy_ne_zero (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hij : i < j) (hu : (moduleDegree μ (hg0 i)).2
    = (moduleDegree μ (hg0 j)).2) : schreyerSyzygy hμ hg hg0 i j ≠ 0 := by
  intro h0
  have hc := congrArg (fun v ↦ moduleCoeff v ((moduleDegree μ (hg0 j)).1 - (moduleDegree μ (hg0
  i)).1, i)) h0
  rw [syzygy_eq_sub_tail hμ hg hg0 hu, moduleCoeff_sub, moduleCoeff_moduleMonomial_same,
    moduleCoeff_eq_zero_of_lt (syzygy_tail_lt hμ hg hg0 hij hu), sub_zero, moduleCoeff_zero] at hc
  exact (moduleLeadingCoeff_ne_zero_iff.2 (hg0 j)) hc

/-- Leading module monomial `(α_j - α_i, i)` of `schreyerSyzygy hμ hg hg0 i j` for `i < j`. -/
theorem moduleDegree_schreyerSyzygy (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ
    (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hij : i < j) (hu : (moduleDegree μ (hg0 i)).2
    = (moduleDegree μ (hg0 j)).2) : moduleDegree (schreyerEquiv μ hg0) (schreyerSyzygy_ne_zero hμ
    hg hg0 hij hu) = ((moduleDegree μ (hg0 j)).1 - (moduleDegree μ (hg0 i)).1, i) := by
  have htail := syzygy_tail_lt hμ hg hg0 hij hu
  have hτ_eq := syzygy_eq_sub_tail hμ hg hg0 hu; rw [moduleDegree_eq_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [hτ_eq, mem_moduleSupport_iff, moduleCoeff_sub, moduleCoeff_moduleMonomial_same,
      moduleCoeff_eq_zero_of_lt htail, sub_zero]; exact moduleLeadingCoeff_ne_zero_iff.2 (hg0 j)
  · rw [hτ_eq] at hq
    rcases mem_moduleSupport_sub hq with hq₁ | hq₂
    · rw [Finset.mem_singleton.1 (moduleSupport_moduleMonomial_subset _ _ hq₁)]
    · exact le_of_lt (WithBot.coe_lt_coe.1 ((le_moduleWithBotDegree hq₂).trans_lt htail))

/-- Supremum-form leading module monomial `((α_i ⊔ α_j) - α_i, i)` of a Schreyer syzygy. -/
theorem moduleDegree_schreyerSyzygy_eq_sup_tsub (hμ : IsModuleMonomialOrder μ) (hg :
    IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hij : i < j) (hu :
    (moduleDegree μ (hg0 i)).2 = (moduleDegree μ (hg0 j)).2) : moduleDegree (schreyerEquiv μ hg0)
    (schreyerSyzygy_ne_zero hμ hg hg0 hij hu) = (((moduleDegree μ (hg0 i)).1 ⊔ (moduleDegree μ (hg0
    j)).1) - (moduleDegree μ (hg0 i)).1, i) := by
  rw [moduleDegree_schreyerSyzygy hμ hg hg0 hij hu]; refine Prod.ext ?_ rfl
  ext x; simp only [Finsupp.tsub_apply, Finsupp.sup_apply]; omega

/-- Leading coefficient `moduleLeadingCoeff μ (g j)` of `schreyerSyzygy` (`i < j`). -/
theorem moduleLeadingCoeff_schreyerSyzygy (hμ : IsModuleMonomialOrder μ) (hg :
    IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {i j : κ} (hij : i < j) (hu :
    (moduleDegree μ (hg0 i)).2 = (moduleDegree μ (hg0 j)).2) : moduleLeadingCoeff (schreyerEquiv μ
    hg0) (schreyerSyzygy hμ hg hg0 i j) = moduleLeadingCoeff μ (g j) := by
  rw [moduleLeadingCoeff_of_ne_zero (schreyerSyzygy_ne_zero hμ hg hg0 hij hu),
    moduleDegree_schreyerSyzygy hμ hg hg0 hij hu, syzygy_eq_sub_tail hμ hg hg0 hu, moduleCoeff_sub,
    moduleCoeff_moduleMonomial_same, moduleCoeff_eq_zero_of_lt (syzygy_tail_lt hμ hg hg0 hij hu),
    sub_zero]

/-- The set of all Schreyer syzygies `τ_{i,j}` for `i < j` with matching leading basis index. -/
def schreyerSyzygySet (hμ : IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ (Set.range g) M)
    (hg0 : ∀ k, g k ≠ 0) : Set (κ →₀ MvPolynomial σ R) := {τ | ∃ i j : κ, i < j ∧ (moduleDegree μ
    (hg0 i)).2 = (moduleDegree μ (hg0 j)).2 ∧ τ = schreyerSyzygy hμ hg hg0 i j}

/-- Membership characterization of `MonomialOrder.schreyerSyzygySet`: `τ` belongs to the set if
and only if `τ = schreyerSyzygy hμ hg hg0 i j` for some `i < j` with matching leading basis
indices. -/
@[grind =] lemma mem_schreyerSyzygySet_iff (hμ : IsModuleMonomialOrder μ) (hg :
    IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) {τ : κ →₀ MvPolynomial σ R} : τ ∈
    schreyerSyzygySet hμ hg hg0 ↔ ∃ i j : κ, i < j ∧ (moduleDegree μ (hg0 i)).2 = (moduleDegree μ
    (hg0 j)).2 ∧ τ = schreyerSyzygy hμ hg hg0 i j := Iff.rfl

/-- **Schreyer's Syzygy Theorem**: `schreyerSyzygySet` is a Gröbner basis of
`LinearMap.ker (Finsupp.linearCombination (MvPolynomial σ R) g)`. -/
theorem isModuleGroebnerBasis_schreyerSyzygySet (hμ : IsModuleMonomialOrder μ) (hg :
    IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0) (hgu : ∀ k, IsUnit
    (moduleLeadingCoeff μ (g k))) : IsModuleGroebnerBasis (schreyerEquiv μ hg0) (schreyerSyzygySet
    hμ hg hg0) (LinearMap.ker (linearCombination (MvPolynomial σ R) g)) := by
  have hunit_T : ∀ τ ∈ schreyerSyzygySet hμ hg hg0, τ ≠ 0 → IsUnit (moduleLeadingCoeff
    (schreyerEquiv μ hg0) τ) := by
    rintro _ ⟨i, j, hij, hu, rfl⟩ _
    rw [moduleLeadingCoeff_schreyerSyzygy hμ hg hg0 hij hu]; exact hgu j
  refine (isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd hunit_T).2 ⟨?_, ?_⟩
  · rintro _ ⟨i, j, _, _, rfl⟩; exact schreyerSyzygy_mem_ker hμ hg hg0 i j
  · intro h hh_ker hh0; set di := moduleDegree (schreyerEquiv μ hg0) hh0; set δ := di.1
    set i := di.2
    set p_star : (σ →₀ ℕ) × ι := ((moduleDegree μ (hg0 i)).1 + δ, (moduleDegree μ (hg0 i)).2)
    have hπ_sum : linearCombination (Poly σ R) g h = ∑ q ∈ moduleSupport h, monomial q.1
      (moduleCoeff h q) • g q.2 := by
      conv_lhs => rw [← sum_moduleSupport_moduleMonomial h]; rw [map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [moduleMonomial_def, linearCombination_single]
    have hzero : ∑ q ∈ moduleSupport h, moduleCoeff (monomial q.1 (moduleCoeff h q) • g q.2) p_star
      = 0 := by
      rw [← moduleCoeff_sum, ← hπ_sum, LinearMap.mem_ker.1 hh_ker, moduleCoeff_zero]
    have hex : ∃ q ∈ moduleSupport h, q ≠ di ∧ moduleCoeff (monomial q.1 (moduleCoeff h q) • g q.2)
      p_star ≠ 0 := by
      by_contra! hall
      rw [Finset.sum_eq_single di (fun q hq hne ↦ hall q hq hne) (fun hnot ↦ absurd
        (moduleDegree_mem_moduleSupport hh0) hnot), moduleCoeff_monomial_smul_add, ←
        moduleLeadingCoeff_of_ne_zero (hg0 i)] at hzero
      exact mem_moduleSupport_iff.1 (moduleDegree_mem_moduleSupport hh0) ((hgu
        i).mul_left_eq_zero.1 hzero)
    obtain ⟨⟨β, j⟩, hqj_mem, hqj_ne, hqj_coeff⟩ := hex
    have hle_p : μ p_star ≤ μ ((moduleDegree μ (hg0 j)).1 + β, (moduleDegree μ (hg0 j)).2) :=
      WithBot.coe_le_coe.1 ((le_moduleWithBotDegree (mem_moduleSupport_iff.2 hqj_coeff)).trans
      (moduleWithBotDegree_monomial_smul_le hμ β _ (hg0 j)))
    rcases (schreyerEquiv_le_iff μ hg0).1 (le_apply_moduleDegree hh0 hqj_mem) with
        hlt_p | ⟨heq_p, hij_le⟩
    · exact absurd hlt_p (not_lt_of_ge hle_p)
    · have hinj := μ.injective heq_p
      have hα_eq : (moduleDegree μ (hg0 j)).1 + β = (moduleDegree μ (hg0 i)).1 + δ := (Prod.mk.inj
        hinj).1
      have hu_eq : (moduleDegree μ (hg0 i)).2 = (moduleDegree μ (hg0 j)).2 := (Prod.mk.inj
        hinj).2.symm
      have hij : i < j := lt_of_le_of_ne hij_le fun hji ↦ hqj_ne (by
        subst hji; exact Prod.ext (add_left_cancel hα_eq) rfl)
      refine ⟨schreyerSyzygy hμ hg hg0 i j, ⟨i, j, hij, hu_eq, rfl⟩, schreyerSyzygy_ne_zero hμ hg
        hg0 hij hu_eq, ?_, ?_⟩
      · rw [moduleDegree_schreyerSyzygy hμ hg hg0 hij hu_eq]
      · rw [moduleDegree_schreyerSyzygy hμ hg hg0 hij hu_eq]; intro x
        have hx := congrArg (fun f : σ →₀ ℕ ↦ f x) hα_eq
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hx ⊢; omega

/-- **Schreyer's Syzygy Theorem** (syzygy generation). -/
theorem ker_linearCombination_eq_span_schreyerSyzygySet [WellFoundedGT κ] (hμ :
    IsModuleMonomialOrder μ) (hg : IsModuleGroebnerBasis μ (Set.range g) M) (hg0 : ∀ k, g k ≠ 0)
    (hgu : ∀ k, IsUnit (moduleLeadingCoeff μ (g k))) : LinearMap.ker (linearCombination
    (MvPolynomial σ R) g) = span (MvPolynomial σ R) (schreyerSyzygySet hμ hg hg0) :=
    (isModuleGroebnerBasis_schreyerSyzygySet hμ hg hg0 hgu).submodule_eq_span
    (isModuleMonomialOrder_schreyerEquiv hμ hg0)
end SchreyerSyzygyTheorem

section SeparationWitnesses

/-- Nontrivial positive witness for `IsModuleMonomialOrder` on `(Fin 2 →₀ ℕ) × Fin 2`. -/
theorem exists_nontrivial_isModuleMonomialOrder : ∃ μ : ((Fin 2 →₀ ℕ) × Fin 2) ≃ (Fin 2)ᵒᵈ ×ₗ
    (MonomialOrder.lex (σ := Fin 2)).syn, IsModuleMonomialOrder μ :=
  ⟨potEquiv MonomialOrder.lex (Fin 2), isModuleMonomialOrder_potEquiv MonomialOrder.lex (Fin 2)⟩

/-- Nontrivial negative witness for `IsModuleMonomialOrder` on `(Fin 2 →₀ ℕ) × Fin 2`. -/
theorem exists_nontrivial_not_isModuleMonomialOrder : ∃ μ : ((Fin 2 →₀ ℕ) × Fin 2) ≃ (Fin 2)ᵒᵈ ×ₗ
    (MonomialOrder.lex (σ := Fin 2)).syn, ¬ IsModuleMonomialOrder μ := by
  classical
  let μ₀ := potEquiv (MonomialOrder.lex (σ := Fin 2)) (Fin 2)
  let p₀ : (Fin 2 →₀ ℕ) × Fin 2 := (0, 0); let p₁ : (Fin 2 →₀ ℕ) × Fin 2 := (single 0 1, 0)
  refine ⟨(Equiv.swap p₀ p₁).trans μ₀, fun hμ ↦ not_lt_of_ge (a := μ₀ p₁) (b := μ₀ p₀) ?_ ?_⟩
  · have hle := hμ.le_add p₀ (single 0 1)
    rw [show (p₀.1 + single 0 1, p₀.2) = p₁ by simp [p₀, p₁]] at hle
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hle
  · exact potEquiv_lt_iff.2 <| Or.inr ⟨rfl, MonomialOrder.lex_lt_iff.2 <|
      Finsupp.Lex.lt_iff.2 ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [p₀, p₁]⟩⟩

/-- Nontrivial positive witness for `IsModuleGroebnerBasis` over `MvPolynomial (Fin 2) ℚ`. -/
theorem exists_nontrivial_isModuleGroebnerBasis : ∃ (G : Set (Fin 2 →₀ MvPolynomial (Fin 2) ℚ))
    (M : Submodule (MvPolynomial (Fin 2) ℚ) (Fin 2 →₀ MvPolynomial (Fin 2) ℚ)), G.Nonempty ∧
    IsModuleGroebnerBasis (potEquiv MonomialOrder.lex (Fin 2)) G M := by
  let g₀ : Fin 2 →₀ Poly (Fin 2) ℚ := moduleMonomial (single 0 1, 0) 1
  exact ⟨{g₀}, span (Poly (Fin 2) ℚ) {g₀}, ⟨g₀, Set.mem_singleton g₀⟩,
    isModuleGroebnerBasis_span_of_isModuleRemainder_sVector_zero
      (isModuleMonomialOrder_potEquiv MonomialOrder.lex (Fin 2))
      (fun g hg _ ↦ by rw [Set.mem_singleton_iff.1 hg, moduleLeadingCoeff_moduleMonomial]; exact
        isUnit_one)
      (fun g₁ hg₁ g₂ hg₂ ↦ by
        rw [Set.mem_singleton_iff.1 hg₁, Set.mem_singleton_iff.1 hg₂, moduleSVector_self]
        exact isModuleRemainder_zero_left_iff.2 rfl)⟩

/-- Nontrivial negative witness for `IsModuleGroebnerBasis` over `MvPolynomial (Fin 2) ℚ`. -/
theorem exists_nontrivial_not_isModuleGroebnerBasis : ∃ (G : Set (Fin 2 →₀ MvPolynomial (Fin 2) ℚ))
    (M : Submodule (MvPolynomial (Fin 2) ℚ) (Fin 2 →₀ MvPolynomial (Fin 2) ℚ)), G ⊆ M ∧
    span (MvPolynomial (Fin 2) ℚ) G = M ∧
    ¬ IsModuleGroebnerBasis (potEquiv MonomialOrder.lex (Fin 2)) G M := by
  let μ := potEquiv (MonomialOrder.lex (σ := Fin 2)) (Fin 2)
  let e₀ : Fin 2 →₀ Poly (Fin 2) ℚ := moduleMonomial (0, 0) 1
  let x₀e₀ : Fin 2 →₀ Poly (Fin 2) ℚ := moduleMonomial (single 0 1, 0) 1
  let G : Set (Fin 2 →₀ Poly (Fin 2) ℚ) := {x₀e₀ + e₀, x₀e₀}
  refine ⟨G, span (Poly (Fin 2) ℚ) G, subset_span, rfl, fun hGB ↦ ?_⟩
  have he₀_mem : e₀ ∈ span (Poly (Fin 2) ℚ) G := add_sub_cancel_left x₀e₀ e₀ ▸ sub_mem
    (subset_span (Set.mem_insert _ _)) (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have he₀_ne : e₀ ≠ 0 := by simp [e₀]
  obtain ⟨g, hgG, hg0, _, hα⟩ := hGB.exists_moduleDegree_dvd he₀_mem he₀_ne
  rw [show moduleDegree μ he₀_ne = (0, 0) from moduleDegree_moduleMonomial (0, 0) one_ne_zero] at hα
  have hne : ((single 0 1, 0) : (Fin 2 →₀ ℕ) × Fin 2) ≠ (0, 0) := fun h ↦ by
    simpa using congrArg (fun p : (Fin 2 →₀ ℕ) × Fin 2 ↦ p.1 0) h
  rcases hgG with rfl | hg_x₀
  · have hdeg : moduleDegree μ hg0 = (single 0 1, 0) := (moduleDegree_eq_iff hg0).2
      ⟨by rw [mem_moduleSupport_iff, moduleCoeff_add, moduleCoeff_moduleMonomial_same,
          moduleCoeff_moduleMonomial_of_ne hne.symm, add_zero]; exact one_ne_zero,
        fun q hq ↦ (mem_moduleSupport_add hq).elim
          (fun h₁ ↦ by rw [Finset.mem_singleton.1 (moduleSupport_moduleMonomial_subset _ _ h₁)])
          (fun h₂ ↦ by
            rw [Finset.mem_singleton.1 (moduleSupport_moduleMonomial_subset _ _ h₂)]
            exact (isModuleMonomialOrder_potEquiv MonomialOrder.lex (Fin 2)).le_of_le 0
              bot_le)⟩
    rw [hdeg] at hα; simpa using hα 0
  · subst hg_x₀
    rw [show moduleDegree μ hg0 = (single 0 1, 0) from
      moduleDegree_moduleMonomial (single 0 1, 0) one_ne_zero] at hα; simpa using hα 0
end SeparationWitnesses

end MonomialOrder
