module

public import PaperLib.Computability.Weihrauch.Problem.Defs

/-!
# Continuous Weihrauch Reducibility, Degree Posets, and Separations

This module develops continuous (boldface) Weihrauch reducibility `Weihrauch.Problem.WeihrauchLe`
(`≤_W`) and strong continuous Weihrauch reducibility `Weihrauch.Problem.StrongWeihrauchLe`
(`≤_{sW}`) on bundled computational problems `Weihrauch.Problem X Y`
(`PaperLib.Computability.Weihrauch.Problem.Defs`). We define post-processor domains, mutual
equivalences, strict reductions, and finite parallelizability; construct the preorder and quotient
partial-order structures of Weihrauch degrees `Weihrauch.Problem.WeihrauchDegree` and strong
Weihrauch degrees `Weihrauch.Problem.StrongWeihrauchDegree` together with the canonical monotone
surjection between them; prove monotonicity of binary products under both reducibilities; and
separate `WeihrauchLe` from `StrongWeihrauchLe` via `idBaire` and `lpo`, alongside non-vacuity
witnesses.

## Main declarations

- `Weihrauch.Problem.postDom`, `Weihrauch.Problem.WeihrauchLe`,
  `Weihrauch.Problem.strongPostDom`, `Weihrauch.Problem.StrongWeihrauchLe`,
  `Weihrauch.Problem.WeihrauchEquiv`, `Weihrauch.Problem.StrongWeihrauchEquiv`,
  `Weihrauch.Problem.WeihrauchLt`, `Weihrauch.Problem.StrongWeihrauchLt`,
  `Weihrauch.Problem.IsFinitelyParallelizable`: continuous Weihrauch and strong Weihrauch
  reducibilities, equivalences, strict reductions, and finite parallelizability.
- `Weihrauch.Problem.weihrauchPreorder`, `Weihrauch.Problem.strongWeihrauchPreorder`,
  `Weihrauch.Problem.weihrauchSetoid`, `Weihrauch.Problem.WeihrauchDegree`,
  `Weihrauch.Problem.WeihrauchDegree.instPartialOrder`,
  `Weihrauch.Problem.WeihrauchDegree.nontrivial`,
  `Weihrauch.Problem.WeihrauchDegree.instNontrivialNat`,
  `Weihrauch.Problem.strongWeihrauchSetoid`, `Weihrauch.Problem.StrongWeihrauchDegree`,
  `Weihrauch.Problem.StrongWeihrauchDegree.instPartialOrder`,
  `Weihrauch.Problem.StrongWeihrauchDegree.nontrivial`,
  `Weihrauch.Problem.StrongWeihrauchDegree.instNontrivialNat`,
  `Weihrauch.Problem.StrongWeihrauchDegree.toWeihrauchDegree`,
  `Weihrauch.Problem.surjective_toWeihrauchDegree`: preorder structures, quotient degree posets,
  and nontriviality witnesses.
- `Weihrauch.Problem.StrongWeihrauchLe.prod`, `Weihrauch.Problem.WeihrauchLe.prod`,
  `Weihrauch.Problem.idBaire_weihrauchLe_lpo`,
  `Weihrauch.Problem.not_idBaire_strongWeihrauchLe_lpo`,
  `Weihrauch.Problem.zeroHeadTest_strongWeihrauchEquiv_idBool`,
  `Weihrauch.Problem.idBool_strongWeihrauchLe_lpo`,
  `Weihrauch.Problem.zeroHeadTest_strongWeihrauchLe_lpo`: product monotonicity and `LPO`
  reductions/separations.
- `Weihrauch.Problem.exists_strongWeihrauchLt_nat`, `Weihrauch.Problem.exists_weihrauchLt_nat`,
  `Weihrauch.Problem.exists_isFinitelyParallelizable_baire`,
  `Weihrauch.Problem.exists_not_isFinitelyParallelizable_nat`: non-vacuity and non-tautology
  witnesses.
-/

@[expose] public section

namespace Weihrauch

namespace Problem

section Reducibility

variable {X Y Z W : Type*}

/-- Post-processor domain `pdom(Q, P, K)` consisting of sequences `s` with
`evenSubseq s ∈ Q.realizerDom` and `oddSubseq s` naming a valid `P`-output on a point named by
`K (evenSubseq s)`. -/
def postDom (Q : Problem X Y) (P : Problem Z W) (K : (ℕ → ℕ) → (ℕ → ℕ)) : Set (ℕ → ℕ) :=
  {s : ℕ → ℕ | evenSubseq s ∈ Q.realizerDom ∧
    ∃ z w, P.ρX.IsName (K (evenSubseq s)) z ∧ P.ρY.IsName (oddSubseq s) w ∧
      w ∈ P.toMultifunction z}

/-- Definitional unfolding of `Q.postDom P K`. -/
lemma postDom_def (Q : Problem X Y) (P : Problem Z W) (K : (ℕ → ℕ) → (ℕ → ℕ)) :
    Q.postDom P K = {s : ℕ → ℕ | evenSubseq s ∈ Q.realizerDom ∧
      ∃ z w, P.ρX.IsName (K (evenSubseq s)) z ∧ P.ρY.IsName (oddSubseq s) w ∧
        w ∈ P.toMultifunction z} := rfl

/-- Membership characterization for the post-processor domain `Q.postDom P K`. -/
@[simp, grind =] theorem mem_postDom_iff (Q : Problem X Y) (P : Problem Z W)
    (K : (ℕ → ℕ) → (ℕ → ℕ)) {s : ℕ → ℕ} :
    s ∈ Q.postDom P K ↔ evenSubseq s ∈ Q.realizerDom ∧
      ∃ z w, P.ρX.IsName (K (evenSubseq s)) z ∧ P.ρY.IsName (oddSubseq s) w ∧
        w ∈ P.toMultifunction z := Iff.rfl

/-- Continuous Weihrauch reducibility `Q ≤_W P`: there exist `K` continuous on `Q.realizerDom`
mapping into `P.realizerDom` and `H` continuous on `Q.postDom P K` such that `H (interleaveSeq u v)`
names a valid `Q`-output for `x` whenever `u` names `x ∈ Q.dom`, `K u` names `z`, and `v` names
`w ∈ P.toMultifunction z`. -/
def WeihrauchLe (Q : Problem X Y) (P : Problem Z W) : Prop :=
  ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
    ContinuousOn K Q.realizerDom ∧
    (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
    ContinuousOn H (Q.postDom P K) ∧
    ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H (interleaveSeq u v)) y

/-- Definitional unfolding of `Q.WeihrauchLe P`. -/
lemma weihrauchLe_def (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLe P = (∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧ (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.postDom P K) ∧
      ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
        P.ρY.IsName v w → w ∈ P.toMultifunction z →
        ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H (interleaveSeq u v)) y) := rfl

/-- Witness characterization of continuous Weihrauch reducibility `Q.WeihrauchLe P`. -/
@[grind =] theorem weihrauchLe_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLe P ↔ ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧ (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.postDom P K) ∧
      ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
        P.ρY.IsName v w → w ∈ P.toMultifunction z →
        ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H (interleaveSeq u v)) y := Iff.rfl

/-- Strong post-processor domain `spdom(Q, P, K)` consisting of sequences `v` naming a valid
`P`-output on a point named by `K u` for some `u ∈ Q.realizerDom`. -/
def strongPostDom (Q : Problem X Y) (P : Problem Z W) (K : (ℕ → ℕ) → (ℕ → ℕ)) : Set (ℕ → ℕ) :=
  {v : ℕ → ℕ | ∃ u ∈ Q.realizerDom, ∃ z w,
    P.ρX.IsName (K u) z ∧ P.ρY.IsName v w ∧ w ∈ P.toMultifunction z}

/-- Definitional unfolding of `Q.strongPostDom P K`. -/
lemma strongPostDom_def (Q : Problem X Y) (P : Problem Z W) (K : (ℕ → ℕ) → (ℕ → ℕ)) :
    Q.strongPostDom P K = {v : ℕ → ℕ | ∃ u ∈ Q.realizerDom, ∃ z w,
      P.ρX.IsName (K u) z ∧ P.ρY.IsName v w ∧ w ∈ P.toMultifunction z} := rfl

/-- Membership characterization for the strong post-processor domain `Q.strongPostDom P K`. -/
@[simp, grind =] theorem mem_strongPostDom_iff (Q : Problem X Y) (P : Problem Z W)
    (K : (ℕ → ℕ) → (ℕ → ℕ)) {v : ℕ → ℕ} :
    v ∈ Q.strongPostDom P K ↔ ∃ u ∈ Q.realizerDom, ∃ z w,
      P.ρX.IsName (K u) z ∧ P.ρY.IsName v w ∧ w ∈ P.toMultifunction z := Iff.rfl

/-- Strong continuous Weihrauch reducibility `Q ≤_{sW} P`: post-processing `H v` depends solely on
the `P`-output name `v` without direct access to the original input name `u`. -/
def StrongWeihrauchLe (Q : Problem X Y) (P : Problem Z W) : Prop :=
  ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
    ContinuousOn K Q.realizerDom ∧
    (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
    ContinuousOn H (Q.strongPostDom P K) ∧
    ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H v) y

/-- Definitional unfolding of `Q.StrongWeihrauchLe P`. -/
lemma strongWeihrauchLe_def (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLe P = (∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧ (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.strongPostDom P K) ∧
      ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
        P.ρY.IsName v w → w ∈ P.toMultifunction z →
        ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H v) y) := rfl

/-- Witness characterization of strong continuous Weihrauch reducibility `Q.StrongWeihrauchLe P`. -/
@[grind =] theorem strongWeihrauchLe_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLe P ↔ ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧ (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.strongPostDom P K) ∧
      ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
        P.ρY.IsName v w → w ∈ P.toMultifunction z →
        ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H v) y := Iff.rfl

/-- Reflexivity of strong continuous Weihrauch reducibility `StrongWeihrauchLe`. -/
@[refl] theorem StrongWeihrauchLe.refl (P : Problem X Y) : P.StrongWeihrauchLe P :=
  ⟨_root_.id, _root_.id, continuousOn_id, fun _ hu ↦ hu, continuousOn_id,
    fun _ _ _ _ w hu _ hz hv hw ↦ ⟨w, hu.unique hz ▸ hw, hv⟩⟩

/-- Transitivity of strong continuous Weihrauch reducibility `StrongWeihrauchLe`. -/
theorem StrongWeihrauchLe.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.StrongWeihrauchLe Q) (hQP : Q.StrongWeihrauchLe P) :
    R.StrongWeihrauchLe P := by
  rcases hRQ with ⟨K₁, H₁, hK₁_c, hK₁_d, hH₁_c, h₁⟩
  rcases hQP with ⟨K₂, H₂, hK₂_c, hK₂_d, hH₂_c, h₂⟩
  refine ⟨K₂ ∘ K₁, H₁ ∘ H₂, hK₂_c.comp hK₁_c hK₁_d, fun u hu ↦ hK₂_d (K₁ u) (hK₁_d u hu), ?_, ?_⟩
  · have h_sub : R.strongPostDom P (K₂ ∘ K₁) ⊆ Q.strongPostDom P K₂ := by
      rintro v ⟨u, hu, t₁, t₂, ht₁, hv, ht₂⟩
      exact ⟨K₁ u, hK₁_d u hu, t₁, t₂, ht₁, hv, ht₂⟩
    have h_maps : Set.MapsTo H₂ (R.strongPostDom P (K₂ ∘ K₁)) (R.strongPostDom Q K₁) := by
      rintro v ⟨u, hu, t₁, t₂, ht₁, hv, ht₂⟩
      rcases hK₁_d u hu with ⟨z, hz, hz_dom⟩
      rcases h₂ (K₁ u) z t₁ v t₂ hz hz_dom ht₁ hv ht₂ with ⟨w, hw_mem, hw_name⟩
      exact ⟨u, hu, z, w, hz, hw_name, hw_mem⟩
    exact hH₁_c.comp (hH₂_c.mono h_sub) h_maps
  · intro u x t₁ v t₂ hu hx ht₁ hv ht₂
    rcases hK₁_d u ⟨x, hu, hx⟩ with ⟨z, hz, hz_dom⟩
    rcases h₂ (K₁ u) z t₁ v t₂ hz hz_dom ht₁ hv ht₂ with ⟨w, hw_mem, hw_name⟩
    exact h₁ u x z (H₂ v) w hu hx hz hw_name hw_mem

/-- Every strong Weihrauch reduction `Q ≤_{sW} P` induces a Weihrauch reduction `Q ≤_W P`. -/
theorem StrongWeihrauchLe.weihrauchLe {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchLe P) : Q.WeihrauchLe P := by
  rcases h with ⟨K, H, hK_c, hK_d, hH_c, h_pt⟩
  refine ⟨K, fun s ↦ H (oddSubseq s), hK_c, hK_d, ?_, ?_⟩
  · refine hH_c.comp continuous_oddSubseq.continuousOn ?_
    rintro s ⟨hs_even, z, w, hz, hv, hw⟩
    exact ⟨evenSubseq s, hs_even, z, w, hz, hv, hw⟩
  · intro u x z v w hu hx hz hv hw
    simpa only [oddSubseq_interleaveSeq] using h_pt u x z v w hu hx hz hv hw

/-- Reflexivity of continuous Weihrauch reducibility `WeihrauchLe`. -/
@[refl] theorem WeihrauchLe.refl (P : Problem X Y) : P.WeihrauchLe P :=
  (StrongWeihrauchLe.refl P).weihrauchLe

/-- Transitivity of continuous Weihrauch reducibility `WeihrauchLe`. -/
theorem WeihrauchLe.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.WeihrauchLe Q) (hQP : Q.WeihrauchLe P) :
    R.WeihrauchLe P := by
  rcases hRQ with ⟨K₁, H₁, hK₁_c, hK₁_d, hH₁_c, h₁⟩
  rcases hQP with ⟨K₂, H₂, hK₂_c, hK₂_d, hH₂_c, h₂⟩
  let φ : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ interleaveSeq (K₁ (evenSubseq s)) (oddSubseq s)
  let ψ : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ interleaveSeq (evenSubseq s) (H₂ (φ s))
  refine ⟨K₂ ∘ K₁, H₁ ∘ ψ, hK₂_c.comp hK₁_c hK₁_d, fun u hu ↦ hK₂_d (K₁ u) (hK₁_d u hu), ?_, ?_⟩
  · have hφ_c : ContinuousOn φ (R.postDom P (K₂ ∘ K₁)) :=
      continuousOn_interleaveSeq
        (hK₁_c.comp continuous_evenSubseq.continuousOn fun _ hs ↦ hs.1)
        continuous_oddSubseq.continuousOn
    have hφ_maps : Set.MapsTo φ (R.postDom P (K₂ ∘ K₁)) (Q.postDom P K₂) := by
      rintro s ⟨hs_even, t₁, t₂, ht₁, hv, ht₂⟩
      simp only [φ, mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hK₁_d (evenSubseq s) hs_even, t₁, t₂, ht₁, hv, ht₂⟩
    have hψ_c : ContinuousOn ψ (R.postDom P (K₂ ∘ K₁)) :=
      continuousOn_interleaveSeq continuous_evenSubseq.continuousOn (hH₂_c.comp hφ_c hφ_maps)
    have hψ_maps : Set.MapsTo ψ (R.postDom P (K₂ ∘ K₁)) (R.postDom Q K₁) := by
      rintro s ⟨hs_even, t₁, t₂, ht₁, hv, ht₂⟩
      rcases hK₁_d (evenSubseq s) hs_even with ⟨z, hz, hz_dom⟩
      rcases h₂ (K₁ (evenSubseq s)) z t₁ (oddSubseq s) t₂ hz hz_dom ht₁ hv ht₂ with
        ⟨w, hw_mem, hw_name⟩
      simp only [ψ, mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hs_even, z, w, hz, hw_name, hw_mem⟩
    exact hH₁_c.comp hψ_c hψ_maps
  · intro u x t₁ v t₂ hu hx ht₁ hv ht₂
    rcases hK₁_d u ⟨x, hu, hx⟩ with ⟨z, hz, hz_dom⟩
    rcases h₂ (K₁ u) z t₁ v t₂ hz hz_dom ht₁ hv ht₂ with ⟨w, hw_mem, hw_name⟩
    simpa only [Function.comp_apply, ψ, φ, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using
      h₁ u x z (H₂ (interleaveSeq (K₁ u) v)) w hu hx hz hw_name hw_mem

/-- Continuous Weihrauch equivalence `Q ≡_W P`: mutual Weihrauch reducibility
`Q.WeihrauchLe P ∧ P.WeihrauchLe Q`. -/
def WeihrauchEquiv (Q : Problem X Y) (P : Problem Z W) : Prop :=
  Q.WeihrauchLe P ∧ P.WeihrauchLe Q

/-- Definitional unfolding of `Q.WeihrauchEquiv P`. -/
lemma weihrauchEquiv_def (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchEquiv P = (Q.WeihrauchLe P ∧ P.WeihrauchLe Q) := rfl

/-- Characterization of `Q.WeihrauchEquiv P` as mutual Weihrauch reducibility. -/
@[grind =] theorem weihrauchEquiv_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchEquiv P ↔ Q.WeihrauchLe P ∧ P.WeihrauchLe Q := Iff.rfl

/-- Reflexivity of continuous Weihrauch equivalence `WeihrauchEquiv`. -/
@[refl] theorem WeihrauchEquiv.refl (P : Problem X Y) : P.WeihrauchEquiv P :=
  ⟨WeihrauchLe.refl P, WeihrauchLe.refl P⟩

/-- Symmetry of continuous Weihrauch equivalence `WeihrauchEquiv`. -/
@[symm] theorem WeihrauchEquiv.symm {Q : Problem X Y} {P : Problem Z W} (h : Q.WeihrauchEquiv P) :
    P.WeihrauchEquiv Q := ⟨h.2, h.1⟩

/-- Transitivity of continuous Weihrauch equivalence `WeihrauchEquiv`. -/
theorem WeihrauchEquiv.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.WeihrauchEquiv Q) (hQP : Q.WeihrauchEquiv P) :
    R.WeihrauchEquiv P := ⟨hRQ.1.trans hQP.1, hQP.2.trans hRQ.2⟩

/-- Strong continuous Weihrauch equivalence `Q ≡_{sW} P`: mutual strong Weihrauch reducibility
`Q.StrongWeihrauchLe P ∧ P.StrongWeihrauchLe Q`. -/
def StrongWeihrauchEquiv (Q : Problem X Y) (P : Problem Z W) : Prop :=
  Q.StrongWeihrauchLe P ∧ P.StrongWeihrauchLe Q

/-- Definitional unfolding of `Q.StrongWeihrauchEquiv P`. -/
lemma strongWeihrauchEquiv_def (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchEquiv P = (Q.StrongWeihrauchLe P ∧ P.StrongWeihrauchLe Q) := rfl

/-- Characterization of `Q.StrongWeihrauchEquiv P` as mutual strong Weihrauch reducibility. -/
@[grind =] theorem strongWeihrauchEquiv_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchEquiv P ↔ Q.StrongWeihrauchLe P ∧ P.StrongWeihrauchLe Q := Iff.rfl

/-- Reflexivity of strong continuous Weihrauch equivalence `StrongWeihrauchEquiv`. -/
@[refl] theorem StrongWeihrauchEquiv.refl (P : Problem X Y) : P.StrongWeihrauchEquiv P :=
  ⟨StrongWeihrauchLe.refl P, StrongWeihrauchLe.refl P⟩

/-- Symmetry of strong continuous Weihrauch equivalence `StrongWeihrauchEquiv`. -/
@[symm] theorem StrongWeihrauchEquiv.symm {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchEquiv P) : P.StrongWeihrauchEquiv Q := ⟨h.2, h.1⟩

/-- Transitivity of strong continuous Weihrauch equivalence `StrongWeihrauchEquiv`. -/
theorem StrongWeihrauchEquiv.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.StrongWeihrauchEquiv Q) (hQP : Q.StrongWeihrauchEquiv P) :
    R.StrongWeihrauchEquiv P := ⟨hRQ.1.trans hQP.1, hQP.2.trans hRQ.2⟩

/-- Strong Weihrauch equivalence `Q ≡_{sW} P` implies Weihrauch equivalence `Q ≡_W P`. -/
theorem StrongWeihrauchEquiv.weihrauchEquiv {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchEquiv P) : Q.WeihrauchEquiv P := ⟨h.1.weihrauchLe, h.2.weihrauchLe⟩

/-- Strict continuous Weihrauch reducibility `Q <_W P`: `Q.WeihrauchLe P ∧ ¬ P.WeihrauchLe Q`. -/
def WeihrauchLt (Q : Problem X Y) (P : Problem Z W) : Prop :=
  Q.WeihrauchLe P ∧ ¬ P.WeihrauchLe Q

/-- Definitional unfolding of `Q.WeihrauchLt P`. -/
lemma weihrauchLt_def (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLt P = (Q.WeihrauchLe P ∧ ¬ P.WeihrauchLe Q) := rfl

/-- Characterization of strict continuous Weihrauch reducibility `Q.WeihrauchLt P`. -/
@[grind =] theorem weihrauchLt_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLt P ↔ Q.WeihrauchLe P ∧ ¬ P.WeihrauchLe Q := Iff.rfl

/-- Irreflexivity of strict Weihrauch reducibility `WeihrauchLt`. -/
theorem not_weihrauchLt_self (P : Problem X Y) : ¬ P.WeihrauchLt P :=
  fun h ↦ h.2 (WeihrauchLe.refl P)

/-- Transitivity of `WeihrauchLt` followed by `WeihrauchLe`. -/
theorem WeihrauchLt.trans_le {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.WeihrauchLt Q) (hQP : Q.WeihrauchLe P) : R.WeihrauchLt P :=
  ⟨hRQ.1.trans hQP, fun hPR ↦ hRQ.2 (hQP.trans hPR)⟩

/-- Transitivity of `WeihrauchLe` followed by `WeihrauchLt`. -/
theorem WeihrauchLe.trans_lt {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.WeihrauchLe Q) (hQP : Q.WeihrauchLt P) : R.WeihrauchLt P :=
  ⟨hRQ.trans hQP.1, fun hPR ↦ hQP.2 (hPR.trans hRQ)⟩

/-- Transitivity of strict continuous Weihrauch reducibility `WeihrauchLt`. -/
theorem WeihrauchLt.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.WeihrauchLt Q) (hQP : Q.WeihrauchLt P) : R.WeihrauchLt P :=
  hRQ.trans_le hQP.1

/-- Strict strong Weihrauch reducibility `Q <_{sW} P`:
`Q.StrongWeihrauchLe P ∧ ¬ P.StrongWeihrauchLe Q`. -/
def StrongWeihrauchLt (Q : Problem X Y) (P : Problem Z W) : Prop :=
  Q.StrongWeihrauchLe P ∧ ¬ P.StrongWeihrauchLe Q

/-- Definitional unfolding of `Q.StrongWeihrauchLt P`. -/
lemma strongWeihrauchLt_def (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLt P = (Q.StrongWeihrauchLe P ∧ ¬ P.StrongWeihrauchLe Q) := rfl

/-- Characterization of strict strong Weihrauch reducibility `Q.StrongWeihrauchLt P`. -/
@[grind =] theorem strongWeihrauchLt_iff (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLt P ↔ Q.StrongWeihrauchLe P ∧ ¬ P.StrongWeihrauchLe Q := Iff.rfl

/-- Irreflexivity of strict strong Weihrauch reducibility `StrongWeihrauchLt`. -/
theorem not_strongWeihrauchLt_self (P : Problem X Y) : ¬ P.StrongWeihrauchLt P :=
  fun h ↦ h.2 (StrongWeihrauchLe.refl P)

/-- Transitivity of `StrongWeihrauchLt` followed by `StrongWeihrauchLe`. -/
theorem StrongWeihrauchLt.trans_le {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.StrongWeihrauchLt Q) (hQP : Q.StrongWeihrauchLe P) :
    R.StrongWeihrauchLt P :=
  ⟨hRQ.1.trans hQP, fun hPR ↦ hRQ.2 (hQP.trans hPR)⟩

/-- Transitivity of `StrongWeihrauchLe` followed by `StrongWeihrauchLt`. -/
theorem StrongWeihrauchLe.trans_lt {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.StrongWeihrauchLe Q) (hQP : Q.StrongWeihrauchLt P) :
    R.StrongWeihrauchLt P :=
  ⟨hRQ.trans hQP.1, fun hPR ↦ hQP.2 (hPR.trans hRQ)⟩

/-- Transitivity of strict strong Weihrauch reducibility `StrongWeihrauchLt`. -/
theorem StrongWeihrauchLt.trans {R : Problem X Y} {Q : Problem Z W} {T₁ T₂ : Type*}
    {P : Problem T₁ T₂} (hRQ : R.StrongWeihrauchLt Q) (hQP : Q.StrongWeihrauchLt P) :
    R.StrongWeihrauchLt P :=
  hRQ.trans_le hQP.1

/-- A bundled problem `P` is finitely parallelizable if `P ≡_W P.finParallel`. -/
def IsFinitelyParallelizable (P : Problem X Y) : Prop := P.WeihrauchEquiv P.finParallel

/-- Definitional unfolding of `P.IsFinitelyParallelizable`. -/
lemma isFinitelyParallelizable_def (P : Problem X Y) :
    P.IsFinitelyParallelizable = P.WeihrauchEquiv P.finParallel := rfl

/-- Characterization of `P.IsFinitelyParallelizable` as `P.WeihrauchEquiv P.finParallel`. -/
@[simp, grind =] theorem isFinitelyParallelizable_iff (P : Problem X Y) :
    P.IsFinitelyParallelizable ↔ P.WeihrauchEquiv P.finParallel := Iff.rfl

end Reducibility

section Degrees

/-- Preorder on `Problem X Y` given by continuous Weihrauch reducibility `WeihrauchLe`. -/
@[instance_reducible] def weihrauchPreorder (X Y : Type*) : Preorder (Problem X Y) where
  le := WeihrauchLe
  lt := WeihrauchLt
  le_refl := WeihrauchLe.refl
  le_trans _ _ _ := WeihrauchLe.trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Preorder on `Problem X Y` given by strong continuous Weihrauch reducibility
`StrongWeihrauchLe`. -/
@[instance_reducible] def strongWeihrauchPreorder (X Y : Type*) : Preorder (Problem X Y) where
  le := StrongWeihrauchLe
  lt := StrongWeihrauchLt
  le_refl := StrongWeihrauchLe.refl
  le_trans _ _ _ := StrongWeihrauchLe.trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Equivalence relation `Setoid` on `Problem X Y` given by `WeihrauchEquiv`. -/
@[instance_reducible] def weihrauchSetoid (X Y : Type*) : Setoid (Problem X Y) where
  r := WeihrauchEquiv
  iseqv := ⟨WeihrauchEquiv.refl, WeihrauchEquiv.symm, WeihrauchEquiv.trans⟩

/-- Quotient type `𝒲(X, Y)` of bundled problems on `(X, Y)` modulo Weihrauch equivalence. -/
def WeihrauchDegree (X Y : Type*) := Quotient (weihrauchSetoid X Y)

namespace WeihrauchDegree

/-- Quotient projection sending a bundled problem `P : Problem X Y` to its Weihrauch degree. -/
def mk {X Y : Type*} (P : Problem X Y) : WeihrauchDegree X Y :=
  Quotient.mk (weihrauchSetoid X Y) P

/-- Induced partial order on `WeihrauchDegree X Y`. -/
instance instPartialOrder {X Y : Type*} : PartialOrder (WeihrauchDegree X Y) where
  le := Quotient.lift₂ WeihrauchLe fun _ _ _ _ hQ hP ↦
    propext ⟨fun h ↦ hQ.2.trans (h.trans hP.1), fun h ↦ hQ.1.trans (h.trans hP.2)⟩
  le_refl := Quotient.ind WeihrauchLe.refl
  le_trans := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

/-- Order characterization on quotient representatives in `WeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_le_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q ≤ mk P ↔ Q.WeihrauchLe P := Iff.rfl

/-- Equality characterization on quotient representatives in `WeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_eq_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q = mk P ↔ Q.WeihrauchEquiv P :=
  Quotient.eq (r := weihrauchSetoid X Y)

/-- Strict order characterization on quotient representatives in `WeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_lt_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q < mk P ↔ Q.WeihrauchLt P := Iff.rfl

/-- For nonempty represented spaces `(X, ρX)` and `(Y, ρY)`, `WeihrauchDegree X Y` is nontrivial,
separated by the empty-domain problem and the universal-output problem. -/
theorem nontrivial {X Y : Type*} [Nonempty X] [Nonempty Y] (ρX : Representation X)
    (ρY : Representation Y) : Nontrivial (WeihrauchDegree X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let Q : Problem X Y := ⟨ρX, ρY, ⟨fun _ ↦ ∅⟩⟩
  let P : Problem X Y := ⟨ρX, ρY, ⟨fun _ ↦ Set.univ⟩⟩
  refine ⟨⟨mk Q, mk P, fun h ↦ ?_⟩⟩
  rcases (mk_eq_mk_iff.mp h).2 with ⟨K, -, -, hK_d, -, -⟩
  have hu₀ : ρX.someName x₀ ∈ P.realizerDom := ⟨x₀, ρX.isName_someName x₀, ⟨y₀, trivial⟩⟩
  rcases hK_d _ hu₀ with ⟨_, -, ⟨y, hy⟩⟩
  exact hy

/-- The poset of Weihrauch degrees `WeihrauchDegree ℕ ℕ` is nontrivial. -/
instance instNontrivialNat : Nontrivial (WeihrauchDegree ℕ ℕ) :=
  nontrivial Representation.natRep Representation.natRep

end WeihrauchDegree

/-- Equivalence relation `Setoid` on `Problem X Y` given by `StrongWeihrauchEquiv`. -/
@[instance_reducible] def strongWeihrauchSetoid (X Y : Type*) : Setoid (Problem X Y) where
  r := StrongWeihrauchEquiv
  iseqv := ⟨StrongWeihrauchEquiv.refl, StrongWeihrauchEquiv.symm, StrongWeihrauchEquiv.trans⟩

/-- Quotient type `𝒲_s(X, Y)` of bundled problems on `(X, Y)` modulo strong Weihrauch
equivalence. -/
def StrongWeihrauchDegree (X Y : Type*) := Quotient (strongWeihrauchSetoid X Y)

namespace StrongWeihrauchDegree

/-- Quotient projection sending `P : Problem X Y` to its strong Weihrauch degree. -/
def mk {X Y : Type*} (P : Problem X Y) : StrongWeihrauchDegree X Y :=
  Quotient.mk (strongWeihrauchSetoid X Y) P

/-- Induced partial order on `StrongWeihrauchDegree X Y`. -/
instance instPartialOrder {X Y : Type*} :
    PartialOrder (StrongWeihrauchDegree X Y) where
  le := Quotient.lift₂ StrongWeihrauchLe fun _ _ _ _ hQ hP ↦
    propext ⟨fun h ↦ hQ.2.trans (h.trans hP.1), fun h ↦ hQ.1.trans (h.trans hP.2)⟩
  le_refl := Quotient.ind StrongWeihrauchLe.refl
  le_trans := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

/-- Order characterization on quotient representatives in `StrongWeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_le_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q ≤ mk P ↔ Q.StrongWeihrauchLe P := Iff.rfl

/-- Equality characterization on quotient representatives in `StrongWeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_eq_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q = mk P ↔ Q.StrongWeihrauchEquiv P :=
  Quotient.eq (r := strongWeihrauchSetoid X Y)

/-- Strict order characterization on quotient representatives in `StrongWeihrauchDegree X Y`. -/
@[simp, grind =] theorem mk_lt_mk_iff {X Y : Type*} {Q P : Problem X Y} :
    mk Q < mk P ↔ Q.StrongWeihrauchLt P := Iff.rfl

/-- Canonical monotone quotient map from strong Weihrauch degrees to Weihrauch degrees. -/
def toWeihrauchDegree (X Y : Type*) :
    StrongWeihrauchDegree X Y →o WeihrauchDegree X Y where
  toFun := Quotient.lift WeihrauchDegree.mk fun _ _ h ↦
    WeihrauchDegree.mk_eq_mk_iff.mpr h.weihrauchEquiv
  monotone' := Quotient.ind₂ fun _ _ h ↦ h.weihrauchLe

/-- For nonempty represented spaces `(X, ρX)` and `(Y, ρY)`, `StrongWeihrauchDegree X Y` is
nontrivial, separated by the empty-domain problem and the universal-output problem. -/
theorem nontrivial {X Y : Type*} [Nonempty X] [Nonempty Y] (ρX : Representation X)
    (ρY : Representation Y) : Nontrivial (StrongWeihrauchDegree X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let Q : Problem X Y := ⟨ρX, ρY, ⟨fun _ ↦ ∅⟩⟩
  let P : Problem X Y := ⟨ρX, ρY, ⟨fun _ ↦ Set.univ⟩⟩
  refine ⟨⟨mk Q, mk P, fun h ↦ ?_⟩⟩
  rcases (mk_eq_mk_iff.mp h).2 with ⟨K, -, -, hK_d, -, -⟩
  have hu₀ : ρX.someName x₀ ∈ P.realizerDom := ⟨x₀, ρX.isName_someName x₀, ⟨y₀, trivial⟩⟩
  rcases hK_d _ hu₀ with ⟨_, -, ⟨y, hy⟩⟩
  exact hy

/-- The poset of strong Weihrauch degrees `StrongWeihrauchDegree ℕ ℕ` is nontrivial. -/
instance instNontrivialNat : Nontrivial (StrongWeihrauchDegree ℕ ℕ) :=
  nontrivial Representation.natRep Representation.natRep

end StrongWeihrauchDegree

/-- Evaluation of `StrongWeihrauchDegree.toWeihrauchDegree` on `StrongWeihrauchDegree.mk P`. -/
@[simp, grind =] theorem toWeihrauchDegree_mk {X Y : Type*} (P : Problem X Y) :
    StrongWeihrauchDegree.toWeihrauchDegree X Y (StrongWeihrauchDegree.mk P) =
      WeihrauchDegree.mk P := rfl

/-- The canonical order homomorphism from `StrongWeihrauchDegree X Y` to `WeihrauchDegree X Y` is
surjective. -/
theorem surjective_toWeihrauchDegree (X Y : Type*) :
    Function.Surjective (StrongWeihrauchDegree.toWeihrauchDegree X Y) :=
  Quotient.ind fun P ↦ ⟨StrongWeihrauchDegree.mk P, rfl⟩

end Degrees

section ProductMonotonicity

variable {X Y Z W : Type*}

/-- Monotonicity of binary Cartesian products under strong Weihrauch reducibility
`StrongWeihrauchLe`. -/
theorem StrongWeihrauchLe.prod {Q₁ : Problem X Y} {P₁ : Problem Z W} {X₂ Y₂ Z₂ W₂ : Type*}
    {Q₂ : Problem X₂ Y₂} {P₂ : Problem Z₂ W₂} (h₁ : Q₁.StrongWeihrauchLe P₁)
    (h₂ : Q₂.StrongWeihrauchLe P₂) : (Q₁.prod Q₂).StrongWeihrauchLe (P₁.prod P₂) := by
  rcases h₁ with ⟨K₁, H₁, hK₁_c, hK₁_d, hH₁_c, h₁_pt⟩
  rcases h₂ with ⟨K₂, H₂, hK₂_c, hK₂_d, hH₂_c, h₂_pt⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ interleaveSeq (K₁ (evenSubseq w)) (K₂ (oddSubseq w))
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun v ↦ interleaveSeq (H₁ (evenSubseq v)) (H₂ (oddSubseq v))
  refine ⟨K, H, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_interleaveSeq
      (hK₁_c.comp continuous_evenSubseq.continuousOn fun _ hw ↦
        (mem_prod_realizerDom_iff.mp hw).1)
      (hK₂_c.comp continuous_oddSubseq.continuousOn fun _ hw ↦
        (mem_prod_realizerDom_iff.mp hw).2)
  · intro w hw
    rcases mem_prod_realizerDom_iff.mp hw with ⟨hw₁, hw₂⟩
    simp only [K, mem_prod_realizerDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact ⟨hK₁_d (evenSubseq w) hw₁, hK₂_d (oddSubseq w) hw₂⟩
  · refine continuousOn_interleaveSeq
      (hH₁_c.comp continuous_evenSubseq.continuousOn ?_)
      (hH₂_c.comp continuous_oddSubseq.continuousOn ?_)
    · rintro v ⟨u, hu, z, w, hz, hv, hw⟩
      rcases mem_prod_realizerDom_iff.mp hu with ⟨hu₁, -⟩
      simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
        prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hz hv hw
      exact ⟨evenSubseq u, hu₁, z.1, w.1, hz.1, hv.1, hw.1⟩
    · rintro v ⟨u, hu, z, w, hz, hv, hw⟩
      rcases mem_prod_realizerDom_iff.mp hu with ⟨-, hu₂⟩
      simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, oddSubseq_interleaveSeq,
        prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hz hv hw
      exact ⟨oddSubseq u, hu₂, z.2, w.2, hz.2, hv.2, hw.2⟩
  · intro u x z v w hu hx hz hv hw
    simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq, dom_eq, prod_toMultifunction, Multifunction.prod_dom,
      Multifunction.prod_apply, Set.mem_prod] at hu hx hz hv hw
    rcases h₁_pt (evenSubseq u) x.1 z.1 (evenSubseq v) w.1 hu.1 hx.1 hz.1 hv.1 hw.1 with
      ⟨y₁, hy₁_mem, hy₁_name⟩
    rcases h₂_pt (oddSubseq u) x.2 z.2 (oddSubseq v) w.2 hu.2 hx.2 hz.2 hv.2 hw.2 with
      ⟨y₂, hy₂_mem, hy₂_name⟩
    refine ⟨(y₁, y₂), ?_, ?_⟩
    · simp only [prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod]
      exact ⟨hy₁_mem, hy₂_mem⟩
    · simp only [H, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq]
      exact ⟨hy₁_name, hy₂_name⟩

/-- Monotonicity of binary Cartesian products under continuous Weihrauch reducibility
`WeihrauchLe`. -/
theorem WeihrauchLe.prod {Q₁ : Problem X Y} {P₁ : Problem Z W} {X₂ Y₂ Z₂ W₂ : Type*}
    {Q₂ : Problem X₂ Y₂} {P₂ : Problem Z₂ W₂} (h₁ : Q₁.WeihrauchLe P₁)
    (h₂ : Q₂.WeihrauchLe P₂) : (Q₁.prod Q₂).WeihrauchLe (P₁.prod P₂) := by
  rcases h₁ with ⟨K₁, H₁, hK₁_c, hK₁_d, hH₁_c, h₁_pt⟩
  rcases h₂ with ⟨K₂, H₂, hK₂_c, hK₂_d, hH₂_c, h₂_pt⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ interleaveSeq (K₁ (evenSubseq w)) (K₂ (oddSubseq w))
  let π₁ : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun s ↦ interleaveSeq (evenSubseq (evenSubseq s)) (evenSubseq (oddSubseq s))
  let π₂ : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun s ↦ interleaveSeq (oddSubseq (evenSubseq s)) (oddSubseq (oddSubseq s))
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ interleaveSeq (H₁ (π₁ s)) (H₂ (π₂ s))
  refine ⟨K, H, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_interleaveSeq
      (hK₁_c.comp continuous_evenSubseq.continuousOn fun _ hw ↦
        (mem_prod_realizerDom_iff.mp hw).1)
      (hK₂_c.comp continuous_oddSubseq.continuousOn fun _ hw ↦
        (mem_prod_realizerDom_iff.mp hw).2)
  · intro w hw
    rcases mem_prod_realizerDom_iff.mp hw with ⟨hw₁, hw₂⟩
    simp only [K, mem_prod_realizerDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact ⟨hK₁_d (evenSubseq w) hw₁, hK₂_d (oddSubseq w) hw₂⟩
  · have hπ₁ : Continuous π₁ := continuous_interleaveSeq.comp
      ((continuous_evenSubseq.comp continuous_evenSubseq).prodMk
        (continuous_evenSubseq.comp continuous_oddSubseq))
    have hπ₂ : Continuous π₂ := continuous_interleaveSeq.comp
      ((continuous_oddSubseq.comp continuous_evenSubseq).prodMk
        (continuous_oddSubseq.comp continuous_oddSubseq))
    refine continuousOn_interleaveSeq
      (hH₁_c.comp hπ₁.continuousOn ?_) (hH₂_c.comp hπ₂.continuousOn ?_)
    · rintro s ⟨hs_dom, z, w, hz, hv, hw⟩
      rcases mem_prod_realizerDom_iff.mp hs_dom with ⟨hs₁, -⟩
      simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
        prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hz hv hw
      simp only [π₁, mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hs₁, z.1, w.1, hz.1, hv.1, hw.1⟩
    · rintro s ⟨hs_dom, z, w, hz, hv, hw⟩
      rcases mem_prod_realizerDom_iff.mp hs_dom with ⟨-, hs₂⟩
      simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, oddSubseq_interleaveSeq,
        prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hz hv hw
      simp only [π₂, mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hs₂, z.2, w.2, hz.2, hv.2, hw.2⟩
  · intro u x z v w hu hx hz hv hw
    simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq, dom_eq, prod_toMultifunction, Multifunction.prod_dom,
      Multifunction.prod_apply, Set.mem_prod] at hu hx hz hv hw
    rcases h₁_pt (evenSubseq u) x.1 z.1 (evenSubseq v) w.1 hu.1 hx.1 hz.1 hv.1 hw.1 with
      ⟨y₁, hy₁_mem, hy₁_name⟩
    rcases h₂_pt (oddSubseq u) x.2 z.2 (oddSubseq v) w.2 hu.2 hx.2 hz.2 hv.2 hw.2 with
      ⟨y₂, hy₂_mem, hy₂_name⟩
    refine ⟨(y₁, y₂), ?_, ?_⟩
    · simp only [prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod]
      exact ⟨hy₁_mem, hy₂_mem⟩
    · simp only [H, π₁, π₂, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq]
      exact ⟨hy₁_name, hy₂_name⟩

end ProductMonotonicity

section Separations

/-- The Baire-space identity problem `idBaire` reduces to `lpo` under continuous Weihrauch
reducibility `WeihrauchLe`. -/
theorem idBaire_weihrauchLe_lpo : idBaire.WeihrauchLe lpo := by
  refine ⟨_root_.id, evenSubseq, continuousOn_id, fun _ _ ↦ by simp,
    continuous_evenSubseq.continuousOn, ?_⟩
  intro u x _ v _ hu _ _ _ _
  simp only [idBaire_ρX, Representation.isName_idBaire_iff] at hu
  exact ⟨x, by simp, by simp [hu]⟩

/-- The Baire-space identity problem `idBaire` does not strongly reduce to `lpo` because `lpo`
takes only two truth values whereas Baire space contains three pairwise distinct constant
sequences. -/
theorem not_idBaire_strongWeihrauchLe_lpo : ¬ idBaire.StrongWeihrauchLe lpo := by
  rintro ⟨K, H, -, -, -, h_pt⟩
  have h_two : ∀ u : ℕ → ℕ, u = H (fun _ ↦ 0) ∨ u = H (fun _ ↦ 1) := fun u ↦ by
    cases hb : lpoFun (K u)
    · right
      rcases h_pt u u (K u) (fun _ ↦ 1) false (by simp) (by simp) (by simp) (by simp)
        (by simp [hb]) with ⟨y, hy_mem, hy_name⟩
      simp only [idBaire_toMultifunction, Multifunction.id_apply, Set.mem_singleton_iff] at hy_mem
      simp only [idBaire_ρY, Representation.isName_idBaire_iff] at hy_name
      exact hy_mem.symm.trans hy_name.symm
    · left
      rcases h_pt u u (K u) (fun _ ↦ 0) true (by simp) (by simp) (by simp) (by simp)
        (by simp [hb]) with ⟨y, hy_mem, hy_name⟩
      simp only [idBaire_toMultifunction, Multifunction.id_apply, Set.mem_singleton_iff] at hy_mem
      simp only [idBaire_ρY, Representation.isName_idBaire_iff] at hy_name
      exact hy_mem.symm.trans hy_name.symm
  let u₀ : ℕ → ℕ := fun _ ↦ 0; let u₁ : ℕ → ℕ := fun _ ↦ 1; let u₂ : ℕ → ℕ := fun _ ↦ 2
  have h01 : u₀ ≠ u₁ := fun h ↦ by have := congrFun h 0; simp [u₀, u₁] at this
  have h02 : u₀ ≠ u₂ := fun h ↦ by have := congrFun h 0; simp [u₀, u₂] at this
  have h12 : u₁ ≠ u₂ := fun h ↦ by have := congrFun h 0; simp [u₁, u₂] at this
  rcases h_two u₀ with h0 | h0 <;> rcases h_two u₁ with h1 | h1
  · exact h01 (h0.trans h1.symm)
  · exact (h_two u₂).elim (fun h2 ↦ h02 (h0.trans h2.symm)) (fun h2 ↦ h12 (h1.trans h2.symm))
  · exact (h_two u₂).elim (fun h2 ↦ h12 (h1.trans h2.symm)) (fun h2 ↦ h02 (h0.trans h2.symm))
  · exact h01 (h0.trans h1.symm)

/-- The continuous zero-head test `zeroHeadTest` is strongly Weihrauch equivalent to `idBool`. -/
theorem zeroHeadTest_strongWeihrauchEquiv_idBool :
    zeroHeadTest.StrongWeihrauchEquiv idBool := by
  refine ⟨?_, ?_⟩
  · refine ⟨_root_.id, _root_.id, continuousOn_id, fun _ _ ↦ by simp, continuousOn_id, ?_⟩
    intro u x z v w hu _ hz hv hw
    simp only [zeroHeadTest_ρX, Representation.isName_idBaire_iff] at hu
    simp only [idBool_ρX, idBool_ρY, Representation.isName_boolRep_iff] at hz hv
    simp only [idBool_toMultifunction, Multifunction.id_apply, Set.mem_singleton_iff] at hw
    exact ⟨decide (x 0 = 0), by simp, by simp [hv, hw, ← hz, hu]⟩
  · refine ⟨_root_.id, _root_.id, continuousOn_id, fun _ _ ↦ by simp, continuousOn_id, ?_⟩
    intro u x z v w hu _ hz hv hw
    simp only [idBool_ρX, Representation.isName_boolRep_iff] at hu
    simp only [zeroHeadTest_ρX, Representation.isName_idBaire_iff] at hz
    simp only [zeroHeadTest_ρY, Representation.isName_boolRep_iff] at hv
    simp only [zeroHeadTest_toMultifunction, Multifunction.ofFun_apply,
      Set.mem_singleton_iff] at hw
    exact ⟨x, by simp, by simp [hv, hw, ← hz, hu]⟩

/-- The Boolean identity problem `idBool` strongly Weihrauch reduces to `lpo`. -/
theorem idBool_strongWeihrauchLe_lpo : idBool.StrongWeihrauchLe lpo := by
  refine ⟨fun u _ ↦ u 0, _root_.id, (continuous_pi fun _ ↦ continuous_apply 0).continuousOn,
    fun _ _ ↦ by simp, continuousOn_id, ?_⟩
  intro u x z v w hu _ hz hv hw
  simp only [idBool_ρX, Representation.isName_boolRep_iff] at hu
  simp only [lpo_ρX, Representation.isName_idBaire_iff] at hz
  simp only [lpo_ρY, Representation.isName_boolRep_iff] at hv
  simp only [lpo_toMultifunction, Multifunction.ofFun_apply, Set.mem_singleton_iff] at hw
  refine ⟨x, by simp, ?_⟩
  subst hz
  by_cases h0 : u 0 = 0
  · simp [hv, hw, ← hu, h0]
  · have hlpo : lpoFun (fun _ ↦ u 0) = false := (lpoFun_eq_false_iff _).mpr ⟨0, h0⟩
    simp [hv, hw, hlpo, ← hu, h0]

/-- The continuous zero-head test `zeroHeadTest` strongly Weihrauch reduces to `lpo`. -/
theorem zeroHeadTest_strongWeihrauchLe_lpo : zeroHeadTest.StrongWeihrauchLe lpo :=
  zeroHeadTest_strongWeihrauchEquiv_idBool.1.trans idBool_strongWeihrauchLe_lpo

end Separations

section Witnesses

private lemma emptyNat_strongWeihrauchLe_idNat :
    (ofPartialFun Representation.natRep Representation.natRep ∅ _root_.id).StrongWeihrauchLe
      (Problem.id Representation.natRep) := by
  let Q : Problem ℕ ℕ := ofPartialFun Representation.natRep Representation.natRep ∅ _root_.id
  have hQ : Q.realizerDom = ∅ := by simp [Q, realizerDom_ofPartialFun]
  refine ⟨_root_.id, _root_.id, continuousOn_id, fun u hu ↦ by simp [Q, hQ] at hu,
    continuousOn_id, fun u x _ _ _ hu hx _ _ _ ↦ ?_⟩
  have hmem : u ∈ Q.realizerDom := ⟨x, hu, hx⟩
  simp [hQ] at hmem

private lemma not_idNat_weihrauchLe_emptyNat :
    ¬ (Problem.id Representation.natRep).WeihrauchLe
      (ofPartialFun Representation.natRep Representation.natRep ∅ _root_.id) := by
  rintro ⟨K, -, -, hK_d, -, -⟩
  have hmem := hK_d (fun _ ↦ 0) (by simp)
  simp [realizerDom_ofPartialFun] at hmem

/-- Non-vacuity witness on `ℕ`: there exist bundled problems `Q, P : Problem ℕ ℕ` satisfying
`Q.StrongWeihrauchLt P`. -/
theorem exists_strongWeihrauchLt_nat : ∃ Q P : Problem ℕ ℕ, Q.StrongWeihrauchLt P :=
  ⟨_, _, emptyNat_strongWeihrauchLe_idNat, fun h ↦ not_idNat_weihrauchLe_emptyNat h.weihrauchLe⟩

/-- Non-vacuity witness on `ℕ`: there exist bundled problems `Q, P : Problem ℕ ℕ` satisfying
`Q.WeihrauchLt P`. -/
theorem exists_weihrauchLt_nat : ∃ Q P : Problem ℕ ℕ, Q.WeihrauchLt P :=
  ⟨_, _, emptyNat_strongWeihrauchLe_idNat.weihrauchLe, not_idNat_weihrauchLe_emptyNat⟩

/-- Positive non-vacuity witness on Baire space: `idBaire` is finitely parallelizable. -/
theorem exists_isFinitelyParallelizable_baire :
    ∃ P : Problem (ℕ → ℕ) (ℕ → ℕ), P.IsFinitelyParallelizable := by
  refine ⟨idBaire,
    (idBaire.isFinitelyParallelizable_iff).mpr (StrongWeihrauchEquiv.weihrauchEquiv ⟨?_, ?_⟩)⟩
  · refine ⟨fun u ↦ prependNat 1 (pairSeq fun _ ↦ u), fun v ↦ unpairSeq (tailSeq v) 0,
      ((continuous_prependNat 1).comp
        (continuous_pairSeq.comp (continuous_pi fun _ ↦ continuous_id))).continuousOn,
      fun _ _ ↦ mem_finParallel_realizerDom_iff.mpr fun _ ↦ by simp,
      (((continuous_apply 0).comp continuous_unpairSeq).comp continuous_tailSeq).continuousOn, ?_⟩
    intro u x z v w hu _ hz hv hw
    simp only [idBaire_ρX, Representation.isName_idBaire_iff] at hu
    simp only [finParallel_ρX, finParallel_ρY, idBaire_ρX, idBaire_ρY,
      Representation.isName_finTupleSigma_iff, Representation.isName_idBaire_iff, prependNat_zero,
      tailSeq_prependNat, unpairSeq_pairSeq] at hz hv
    simp only [finParallel_toMultifunction, Multifunction.mem_finParallel_iff,
      idBaire_toMultifunction, Multifunction.id_apply, Set.mem_singleton_iff] at hw
    have hw1 : w.1 = 1 := hw.1.trans hz.1
    have h0z : 0 < z.1 := hz.1 ▸ Nat.zero_lt_one
    have h0w : 0 < w.1 := hw1 ▸ Nat.zero_lt_one
    have hv0 : unpairSeq (tailSeq v) 0 = u :=
      (hv.2 ⟨0, h0w⟩).trans ((hw.2 0 h0z h0w).trans (hz.2 ⟨0, h0z⟩).symm)
    exact ⟨x, by simp, by simp [hv0, hu]⟩
  · refine ⟨_root_.id, _root_.id, continuousOn_id, fun _ _ ↦ by simp, continuousOn_id, ?_⟩
    intro u x z v w hu _ hz hv hw
    simp only [idBaire_ρX, idBaire_ρY, Representation.isName_idBaire_iff] at hz hv
    simp only [idBaire_toMultifunction, Multifunction.id_apply, Set.mem_singleton_iff] at hw
    have hvu : v = u := hv.trans (hw.trans hz.symm)
    exact ⟨x, by simp, hvu ▸ hu⟩

/-- Negative non-tautology witness on `ℕ`: there exists a bundled problem `P : Problem ℕ ℕ` that is
not finitely parallelizable. -/
theorem exists_not_isFinitelyParallelizable_nat :
    ∃ P : Problem ℕ ℕ, ¬ P.IsFinitelyParallelizable := by
  let P : Problem ℕ ℕ := ofPartialFun Representation.natRep Representation.natRep ∅ _root_.id
  refine ⟨P, fun h ↦ ?_⟩
  rcases h.2 with ⟨K, -, -, hK_d, -, -⟩
  have hw : prependNat 0 (fun _ ↦ 0) ∈ P.finParallel.realizerDom :=
    mem_finParallel_realizerDom_iff.mpr fun i ↦ Fin.elim0 i
  have hmem : K (prependNat 0 (fun _ ↦ 0)) ∈ P.realizerDom := hK_d _ hw
  simp [P, realizerDom_ofPartialFun] at hmem

end Witnesses

end Problem

end Weihrauch
