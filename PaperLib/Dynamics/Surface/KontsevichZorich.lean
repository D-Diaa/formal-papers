module

public import PaperLib.Dynamics.Surface.SymplecticAction

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Kontsevich–Zorich Lifted Zero-Holonomy Submodules and Covering-Tower Isotropic Subspaces

Building on `PaperLib.Dynamics.Surface.SymplecticAction`, this module defines the lifted
zero-holonomy submodule $H_p(R) := p^*(H_1^{(0)}(O_M; R)) \le H_1(O_X; R)$ along finite origami
coverings $p : O_X \to O_M$, proves its symplectic orthogonal-complement characterization
$p^*(H_1^{(0)}(O_M; K)) = H_1^{(0)}(O_X; K) \cap (\ker p_*)^{\perp_{\omega_{O_X}}}$, its dimension
formula $\dim_K H_p(K) = 2 g(O_M) - 2$, and the nondegeneracy of the restricted intersection form
$\omega_{O_X}|_{H_p(K)}$ over characteristic-zero fields, and establishes the existence of nonzero
$\mathrm{Aff}(O_X)$-invariant $\omega_{O_X}$-isotropic subspaces $E \le H_p(K)$ of every dimension
$1 \le r \le g(O_M) - 1$ whenever $\mathrm{Aff}(O_X)$ descends into a subgroup
$\Gamma \le \mathrm{Aff}(O_M)$ acting by $\pm \mathrm{id}$ on $H_1^{(0)}(O_M; K)$.

## Main declarations

- `Dynamics.Origami.IsCovering.liftedZeroHolonomySubmodule`,
  `Dynamics.Origami.IsCovering.liftedZeroHolonomySubmodule_le_zeroHolonomySubmodule`: lifted
  zero-holonomy submodule $H_p(R) = p^*(H_1^{(0)}(O_M; R))$ and inclusion into
  $H_1^{(0)}(O_X; R)$.
- `Dynamics.Origami.IsCovering.liftedZeroHolonomySubmodule_eq_inf_orthogonal`,
  `Dynamics.Origami.IsCovering.finrank_liftedZeroHolonomySubmodule`,
  `Dynamics.Origami.IsCovering.isAlt_restrict_liftedZeroHolonomySubmodule`,
  `Dynamics.Origami.IsCovering.nondegenerate_restrict_liftedZeroHolonomySubmodule`: orthogonal
  characterization, dimension $2 g(O_M) - 2$, and symplectic nondegeneracy of $H_p(K)$.
- `Dynamics.Origami.IsCovering.exists_subgroupInvariant_isotropic_subspace`,
  `Dynamics.Origami.IsCovering.exists_affInvariant_isotropic_subspace`,
  `Dynamics.Origami.IsCovering.exists_maximal_affInvariant_isotropic_subspace`: Kontsevich–Zorich
  isotropic invariant subspaces in origami covering towers.
- `Dynamics.Origami.lThree`, `Dynamics.Origami.lThreeDouble`,
  `Dynamics.Origami.exists_nontrivial_liftedZeroHolonomy_mem_and_notMem`,
  `Dynamics.Origami.exists_nontrivial_isotropic_invariant_subspace_witness`: genus-$2$ L-shaped
  origami, connected degree-$2$ double cover, and `[Nontrivial]` non-vacuity and non-tautology
  witnesses.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Lifted Zero-Holonomy Submodule and Symplectic Restriction -/

section LiftedZeroHolonomy

/-- Lifted zero-holonomy submodule $H_p(R) := p^*(H_1^{(0)}(O_M; R)) \le H_1(O_X; R)$ along an
origami covering $p : O_X \to O_M$ with finite upstairs square set `Sq_X`. -/
noncomputable def IsCovering.liftedZeroHolonomySubmodule {Sq_X Sq_M : Type*} [Finite Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (R : Type*) [CommRing R] : Submodule R (O_X.Homology1 R) :=
  (O_M.zeroHolonomySubmodule R).map (hp.homologyPullback R)

/-- Definitional unfolding of `IsCovering.liftedZeroHolonomySubmodule`. -/
lemma IsCovering.liftedZeroHolonomySubmodule_def {Sq_X Sq_M : Type*} [Finite Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (R : Type*) [CommRing R] :
    hp.liftedZeroHolonomySubmodule R =
      (O_M.zeroHolonomySubmodule R).map (hp.homologyPullback R) := rfl

/-- Membership characterization of `IsCovering.liftedZeroHolonomySubmodule`: $\alpha \in H_p(R)$
iff $\alpha = p^*(\beta)$ for some $\beta \in H_1^{(0)}(O_M; R)$. -/
@[simp, grind =]
lemma IsCovering.mem_liftedZeroHolonomySubmodule_iff {Sq_X Sq_M : Type*} [Finite Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (R : Type*) [CommRing R] (α : O_X.Homology1 R) :
    α ∈ hp.liftedZeroHolonomySubmodule R ↔
      ∃ β ∈ O_M.zeroHolonomySubmodule R, hp.homologyPullback R β = α := Iff.rfl

/-- If $f_X \in \mathrm{Aff}(O_X)$ descends along $p : O_X \to O_M$ to $f_M \in \mathrm{Aff}(O_M)$,
then `O_X.affHomologyRep R f_X` preserves `hp.liftedZeroHolonomySubmodule R`. -/
theorem AffDescendsAlong.map_affHomologyRep_liftedZeroHolonomySubmodule
    {Sq_X Sq_M : Type*} [Finite Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M} (hp : IsCovering O_X O_M p)
    {f_X : O_X.Aff} {f_M : O_M.Aff} (hd : AffDescendsAlong O_X O_M p f_X f_M)
    (R : Type*) [CommRing R] :
    (hp.liftedZeroHolonomySubmodule R).map (O_X.affHomologyRep R f_X).toLinearMap =
      hp.liftedZeroHolonomySubmodule R := by
  rw [hp.liftedZeroHolonomySubmodule_def, ← Submodule.map_comp,
    hd.affHomologyRep_comp_homologyPullback hp R, Submodule.map_comp,
    O_M.map_affHomologyRep_zeroHolonomySubmodule R f_M]

/-- Over a connected base origami $O_M$, every lifted zero-holonomy class has zero holonomy in
$O_X$: $H_p(R) \le H_1^{(0)}(O_X; R)$. -/
theorem IsCovering.liftedZeroHolonomySubmodule_le_zeroHolonomySubmodule {Sq_X Sq_M : Type*}
    [Finite Sq_X] {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (R : Type*) [CommRing R] :
    hp.liftedZeroHolonomySubmodule R ≤ O_X.zeroHolonomySubmodule R := by
  cases nonempty_fintype Sq_X; classical
  obtain ⟨t₀⟩ := hM.nonempty
  rintro α ⟨β, hβ, rfl⟩
  rw [SetLike.mem_coe, mem_zeroHolonomySubmodule_iff] at hβ
  rw [mem_zeroHolonomySubmodule_iff, ← hp.holonomyMap_homologyPushforward R,
    hp.homologyPushforward_homologyPullback hM t₀ R, map_nsmul, hβ, smul_zero]

/-- **Orthogonal-complement characterization of `liftedZeroHolonomySubmodule`**: over a
characteristic-zero field $K$, for any covering $p : O_X \to O_M$ between finite origamis with
`Sq_X` nonempty and $O_M$ connected,
$p^*(H_1^{(0)}(O_M; K)) = H_1^{(0)}(O_X; K) \cap (\ker p_*)^{\perp_{\omega_{O_X}}}$. -/
theorem IsCovering.liftedZeroHolonomySubmodule_eq_inf_orthogonal
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Finite Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K] :
    hp.liftedZeroHolonomySubmodule K =
      O_X.zeroHolonomySubmodule K ⊓
        (O_X.intersectionForm K).orthogonal (LinearMap.ker (hp.homologyPushforward K)) := by
  cases nonempty_fintype Sq_X; classical
  obtain ⟨t₀⟩ := hM.nonempty
  obtain ⟨s₀, hs₀⟩ := hp.surjective hM t₀
  have hd_ne : ((Fintype.card {s : Sq_X // p s = t₀} : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨s₀, hs₀⟩⟩))
  rw [hp.orthogonal_ker_homologyPushforward K]
  refine le_antisymm (le_inf (hp.liftedZeroHolonomySubmodule_le_zeroHolonomySubmodule hM K) ?_) ?_
  · rintro α ⟨β, _, rfl⟩; exact ⟨β, rfl⟩
  · rintro α ⟨hα0, β, rfl⟩
    refine ⟨β, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_zeroHolonomySubmodule_iff] at hα0 ⊢
    rw [← hp.holonomyMap_homologyPushforward K, hp.homologyPushforward_homologyPullback hM t₀ K,
      map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hα0
    exact (smul_eq_zero.mp hα0).resolve_left hd_ne

/-- **Dimension formula for `liftedZeroHolonomySubmodule`**: over a characteristic-zero field $K$,
$\dim_K p^*(H_1^{(0)}(O_M; K)) = 2 g(O_M) - 2$ for any covering $p : O_X \to O_M$ between finite
origamis with `Sq_X` nonempty and $O_M$ connected. -/
theorem IsCovering.finrank_liftedZeroHolonomySubmodule
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Fintype Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (hp.liftedZeroHolonomySubmodule K) = 2 * O_M.genus - 2 := by
  let fsub : O_M.zeroHolonomySubmodule K →ₗ[K] O_X.Homology1 K :=
    (hp.homologyPullback K).comp (O_M.zeroHolonomySubmodule K).subtype
  have hrange : LinearMap.range fsub = hp.liftedZeroHolonomySubmodule K := by
    ext α; constructor
    · rintro ⟨⟨β, hβ⟩, rfl⟩; exact ⟨β, hβ, rfl⟩
    · rintro ⟨β, hβ, rfl⟩; exact ⟨⟨β, hβ⟩, rfl⟩
  have hinj : Function.Injective fsub :=
    (hp.injective_homologyPullback hM K).comp Subtype.val_injective
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, O_M.finrank_zeroHolonomySubmodule K hM]

/-- The restriction of `O_X.intersectionForm R` to `hp.liftedZeroHolonomySubmodule R` is
alternating over every commutative ring $R$. -/
theorem IsCovering.isAlt_restrict_liftedZeroHolonomySubmodule {Sq_X Sq_M : Type*} [Finite Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (R : Type*) [CommRing R] :
    ((O_X.intersectionForm R).restrict (hp.liftedZeroHolonomySubmodule R)).IsAlt :=
  fun x ↦ O_X.isAlt_intersectionForm R x.1

/-- Over a characteristic-zero field $K$, the restriction of `O_X.intersectionForm K` to
`hp.liftedZeroHolonomySubmodule K` is nondegenerate for any covering $p : O_X \to O_M$ between
finite origamis with `Sq_X` nonempty and $O_M$ connected. -/
theorem IsCovering.nondegenerate_restrict_liftedZeroHolonomySubmodule
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Finite Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K] :
    ((O_X.intersectionForm K).restrict (hp.liftedZeroHolonomySubmodule K)).Nondegenerate := by
  cases nonempty_fintype Sq_X; classical
  have : Nonempty Sq_M := hM.nonempty
  obtain ⟨t₀⟩ := hM.nonempty
  obtain ⟨s₀, hs₀⟩ := hp.surjective hM t₀
  have hd_ne : ((Fintype.card {s : Sq_X // p s = t₀} : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨s₀, hs₀⟩⟩))
  have hsepL : ((O_X.intersectionForm K).restrict
      (hp.liftedZeroHolonomySubmodule K)).SeparatingLeft := by
    intro x hx
    obtain ⟨α, hα, hx_eq⟩ := (hp.mem_liftedZeroHolonomySubmodule_iff K x.1).mp x.2
    apply Subtype.ext; rw [Submodule.coe_zero, ← hx_eq]
    have hα0 : (⟨α, hα⟩ : O_M.zeroHolonomySubmodule K) = 0 := by
      refine O_M.separatingLeft_restrict_zeroHolonomySubmodule K ⟨α, hα⟩ fun ⟨β, hβ⟩ ↦ ?_
      have hpair := hx ⟨hp.homologyPullback K β,
        (hp.mem_liftedZeroHolonomySubmodule_iff K _).mpr ⟨β, hβ, rfl⟩⟩
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, Subtype.coe_mk, ← hx_eq,
        hp.intersectionForm_pullback_pullback hM t₀ K α β, ← Nat.cast_smul_eq_nsmul K] at hpair
      exact (smul_eq_zero.mp hpair).resolve_left hd_ne
    rw [show α = 0 from congrArg Subtype.val hα0, map_zero]
  exact ⟨hsepL, fun y hy ↦ hsepL y fun x ↦
    (hp.isAlt_restrict_liftedZeroHolonomySubmodule K).isRefl x y (hy x)⟩

end LiftedZeroHolonomy

/-! ### 2. Kontsevich–Zorich Covering-Tower Isotropic Invariant Subspaces -/

section IsotropicInvariantSubspaces

/-- **Subgroup-equivariant Kontsevich–Zorich isotropic subspaces**: if a subgroup
$H \le \mathrm{Aff}(O_X)$ descends along $p : O_X \to O_M$ into $\Gamma \le \mathrm{Aff}(O_M)$
acting on $H_1^{(0)}(O_M; K)$ by $\pm \mathrm{id}$, then for every $1 \le r \le g(O_M) - 1$ there
exists a nonzero $H$-invariant $\omega_{O_X}$-isotropic subspace $E \le p^*(H_1^{(0)}(O_M; K))$ of
dimension $\dim_K E = r$. -/
theorem IsCovering.exists_subgroupInvariant_isotropic_subspace
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Fintype Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K]
    (H : Subgroup O_X.Aff) (Γ : Subgroup O_M.Aff)
    (hdesc : ∀ f ∈ H, ∃ g ∈ Γ, AffDescendsAlong O_X O_M p f g)
    (hact : ∀ g ∈ Γ,
      (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = β) ∨
        (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = -β))
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ O_M.genus - 1) :
    ∃ E : Submodule K (O_X.Homology1 K),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule K ∧ Module.finrank K E = r ∧
        (∀ f ∈ H, E.map (O_X.affHomologyRep K f).toLinearMap = E) ∧
        (∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0) ∧
        E ≤ (O_X.intersectionForm K).orthogonal E := by
  set W := hp.liftedZeroHolonomySubmodule K
  obtain ⟨m, b, hb⟩ :=
    (hp.isAlt_restrict_liftedZeroHolonomySubmodule K).exists_basis_toMatrix_eq_J
      (hp.nondegenerate_restrict_liftedZeroHolonomySubmodule hM K)
  have hcardW : 2 * m = 2 * O_M.genus - 2 := by
    have hdim := Module.finrank_eq_card_basis b
    rw [Fintype.card_sum, Fintype.card_fin, hp.finrank_liftedZeroHolonomySubmodule hM K] at hdim
    omega
  have hrm : r ≤ m := by omega
  let emb : Fin r ↪ Fin m ⊕ Fin m :=
    (Fin.castLEEmb hrm).trans (Function.Embedding.inl (α := Fin m) (β := Fin m))
  let v : Fin r → O_X.Homology1 K := fun i ↦ (b (emb i) : O_X.Homology1 K)
  let E : Submodule K (O_X.Homology1 K) := Submodule.span K (Set.range v)
  have hEW : E ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b (emb i)).2)
  have hv_li : LinearIndependent K v :=
    (b.linearIndependent.map' W.subtype W.ker_subtype).comp emb emb.injective
  have hfinE : Module.finrank K E = r := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hE_ne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinE; omega
  have hiso_basis : ∀ i j : Fin r, O_X.intersectionForm K (v i) (v j) = 0 := fun i j ↦ by
    have hmat := congrFun (congrFun hb (emb i)) (emb j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply] at hmat
    change O_X.intersectionForm K ↑(b (emb i)) ↑(b (emb j)) = 0
    simpa [emb, Matrix.J, Matrix.fromBlocks] using hmat
  have hiso : ∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0 := fun x hx y hy ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ O_X.intersectionForm K x y = 0)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hu ↦ by simp [hu]) hx
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun y _ ↦ O_X.intersectionForm K (v i) y = 0)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hw ↦ by simp [hw]) hy
    rintro _ ⟨j, rfl⟩; exact hiso_basis i j
  have horth : E ≤ (O_X.intersectionForm K).orthogonal E := fun x hx ↦
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ hiso y hy x hx
  have hmem_map : ∀ {f : O_X.Aff}, f ∈ H → ∀ {x : O_X.Homology1 K},
      x ∈ E → O_X.affHomologyRep K f x ∈ E := by
    intro f hf x hx
    obtain ⟨g, hg, hd⟩ := hdesc f hf
    obtain ⟨β, hβ, hβx⟩ := hEW hx
    rcases hact g hg with hpos | hneg
    · rw [← hβx, hd.affHomologyRep_homologyPullback hp K β, hpos β hβ, hβx]; exact hx
    · rw [← hβx, hd.affHomologyRep_homologyPullback hp K β, hneg β hβ, map_neg, hβx]
      exact E.neg_mem hx
  have hinv : ∀ f ∈ H, E.map (O_X.affHomologyRep K f).toLinearMap = E := fun f hf ↦
    le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmem_map hf hx) fun x hx ↦
      ⟨O_X.affHomologyRep K f⁻¹ x, hmem_map (H.inv_mem hf) hx, O_X.affHomologyRep_apply_inv K f x⟩
  exact ⟨E, hE_ne, hEW, hfinE, hinv, hiso, horth⟩

/-- **Kontsevich–Zorich covering-tower isotropic invariant subspaces**: if every
$f \in \mathrm{Aff}(O_X)$ descends along an origami covering $p : O_X \to O_M$ to some
$g \in \Gamma \le \mathrm{Aff}(O_M)$ acting on $H_1^{(0)}(O_M; K)$ by $\pm \mathrm{id}$, then for
every $1 \le r \le g(O_M) - 1$ there exists a nonzero $\mathrm{Aff}(O_X)$-invariant
$\omega_{O_X}$-isotropic subspace $E \le p^*(H_1^{(0)}(O_M; K))$ of dimension $\dim_K E = r$. -/
theorem IsCovering.exists_affInvariant_isotropic_subspace
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Fintype Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K]
    (Γ : Subgroup O_M.Aff)
    (hdesc : ∀ f : O_X.Aff, ∃ g ∈ Γ, AffDescendsAlong O_X O_M p f g)
    (hact : ∀ g ∈ Γ,
      (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = β) ∨
        (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = -β))
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ O_M.genus - 1) :
    ∃ E : Submodule K (O_X.Homology1 K),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule K ∧ Module.finrank K E = r ∧
        (∀ f : O_X.Aff, E.map (O_X.affHomologyRep K f).toLinearMap = E) ∧
        (∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0) ∧
        E ≤ (O_X.intersectionForm K).orthogonal E := by
  obtain ⟨E, hne, hle, hdim, hinv, hiso, horth⟩ :=
    hp.exists_subgroupInvariant_isotropic_subspace hM K ⊤ Γ (fun f _ ↦ hdesc f) hact hr₁ hr₂
  exact ⟨E, hne, hle, hdim, fun f ↦ hinv f (Subgroup.mem_top f), hiso, horth⟩

/-- Maximal half-dimensional specialization ($r = g(O_M) - 1$) of
`IsCovering.exists_affInvariant_isotropic_subspace` when $g(O_M) > 1$. -/
theorem IsCovering.exists_maximal_affInvariant_isotropic_subspace
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Fintype Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (K : Type*) [Field K] [CharZero K]
    (hg : 1 < O_M.genus) (Γ : Subgroup O_M.Aff)
    (hdesc : ∀ f : O_X.Aff, ∃ g ∈ Γ, AffDescendsAlong O_X O_M p f g)
    (hact : ∀ g ∈ Γ,
      (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = β) ∨
        (∀ β ∈ O_M.zeroHolonomySubmodule K, O_M.affHomologyRep K g β = -β)) :
    ∃ E : Submodule K (O_X.Homology1 K),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule K ∧ Module.finrank K E = O_M.genus - 1 ∧
        (∀ f : O_X.Aff, E.map (O_X.affHomologyRep K f).toLinearMap = E) ∧
        (∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0) ∧
        E ≤ (O_X.intersectionForm K).orthogonal E :=
  hp.exists_affInvariant_isotropic_subspace hM K Γ hdesc hact (by omega) le_rfl

end IsotropicInvariantSubspaces

/-! ### 3. Genus-2 Covering Tower and Non-Vacuity Witnesses -/

section Witnesses

/-- The connected $3$-square genus-$2$ L-shaped origami `⟨Equiv.swap 0 1, Equiv.swap 0 2⟩` on
`Fin 3`. -/
def lThree : Origami (Fin 3) := ⟨Equiv.swap 0 1, Equiv.swap 0 2⟩

/-- Definitional unfolding of `Origami.lThree`. -/
lemma lThree_def : lThree = ⟨Equiv.swap 0 1, Equiv.swap 0 2⟩ := rfl

/-- Horizontal gluing permutation of `Origami.lThree`. -/
@[simp, grind =] lemma lThree_σa : lThree.σa = Equiv.swap 0 1 := rfl

/-- Vertical gluing permutation of `Origami.lThree`. -/
@[simp, grind =] lemma lThree_σb : lThree.σb = Equiv.swap 0 2 := rfl

/-- `Origami.lThree` is connected. -/
theorem isConnected_lThree : lThree.IsConnected := by
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, rfl⟩
  · exact ⟨⟨lThree.σa, lThree.σa_mem_monodromySubgroup⟩, show lThree.σa (0 : Fin 3) = 1 by decide⟩
  · exact ⟨⟨lThree.σb, lThree.σb_mem_monodromySubgroup⟩, show lThree.σb (0 : Fin 3) = 2 by decide⟩
  · exact ⟨⟨lThree.σa, lThree.σa_mem_monodromySubgroup⟩, show lThree.σa (1 : Fin 3) = 0 by decide⟩
  · exact ⟨1, rfl⟩
  · exact ⟨⟨lThree.σb * lThree.σa,
      Subgroup.mul_mem _ lThree.σb_mem_monodromySubgroup lThree.σa_mem_monodromySubgroup⟩,
      show (lThree.σb * lThree.σa) (1 : Fin 3) = 2 by decide⟩
  · exact ⟨⟨lThree.σb, lThree.σb_mem_monodromySubgroup⟩, show lThree.σb (2 : Fin 3) = 0 by decide⟩
  · exact ⟨⟨lThree.σa * lThree.σb,
      Subgroup.mul_mem _ lThree.σa_mem_monodromySubgroup lThree.σb_mem_monodromySubgroup⟩,
      show (lThree.σa * lThree.σb) (2 : Fin 3) = 1 by decide⟩
  · exact ⟨1, rfl⟩

/-- `Origami.lThree` has a single vertex. -/
@[simp, grind =]
theorem card_vertices_lThree : Fintype.card lThree.Vertices = 1 := by
  have hsub : Subsingleton lThree.Vertices := ⟨fun v₁ v₂ ↦ by
    obtain ⟨s₁, rfl⟩ := lThree.vertexMk_surjective v₁
    obtain ⟨s₂, rfl⟩ := lThree.vertexMk_surjective v₂
    rw [lThree.vertexMk_eq_iff]
    fin_cases s₁ <;> fin_cases s₂
    · exact ⟨0, rfl⟩
    · exact ⟨1, show (lThree.cornerPerm ^ (1 : ℤ)) (0 : Fin 3) = 1 by decide⟩
    · exact ⟨2, show (lThree.cornerPerm ^ (2 : ℤ)) (0 : Fin 3) = 2 by decide⟩
    · exact ⟨-1, show (lThree.cornerPerm ^ (-1 : ℤ)) (1 : Fin 3) = 0 by decide⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, show (lThree.cornerPerm ^ (1 : ℤ)) (1 : Fin 3) = 2 by decide⟩
    · exact ⟨-2, show (lThree.cornerPerm ^ (-2 : ℤ)) (2 : Fin 3) = 0 by decide⟩
    · exact ⟨-1, show (lThree.cornerPerm ^ (-1 : ℤ)) (2 : Fin 3) = 1 by decide⟩
    · exact ⟨0, rfl⟩⟩
  exact Fintype.card_eq_one_iff.mpr ⟨lThree.vertexMk 0, fun v ↦ Subsingleton.elim v _⟩

/-- `Origami.lThree` has topological genus $2$. -/
@[simp, grind =]
theorem genus_lThree : lThree.genus = 2 := by
  rw [lThree.genus_of_nonempty, card_vertices_lThree, Fintype.card_fin]

/-- Horizontal permutation of `Origami.lThreeDouble` on `Fin 2 × Fin 3`. -/
def lThreeDoubleσa : Equiv.Perm (Fin 2 × Fin 3) where
  toFun p := (if p.2 = 2 then Equiv.swap 0 1 p.1 else p.1, Equiv.swap 0 1 p.2)
  invFun p := (if p.2 = 2 then Equiv.swap 0 1 p.1 else p.1, Equiv.swap 0 1 p.2)
  left_inv := fun ⟨a, s⟩ ↦ by fin_cases a <;> fin_cases s <;> decide
  right_inv := fun ⟨a, s⟩ ↦ by fin_cases a <;> fin_cases s <;> decide

/-- Connected $6$-square degree-$2$ origami covering `Origami.lThree` on `Fin 2 × Fin 3`. -/
def lThreeDouble : Origami (Fin 2 × Fin 3) :=
  ⟨lThreeDoubleσa, Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap 0 2)⟩

/-- Definitional unfolding of `Origami.lThreeDouble`. -/
lemma lThreeDouble_def :
    lThreeDouble = ⟨lThreeDoubleσa, Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap 0 2)⟩ := rfl

/-- Horizontal gluing permutation of `Origami.lThreeDouble`. -/
@[simp, grind =] lemma lThreeDouble_σa : lThreeDouble.σa = lThreeDoubleσa := rfl

/-- Vertical gluing permutation of `Origami.lThreeDouble`. -/
@[simp, grind =] lemma lThreeDouble_σb :
    lThreeDouble.σb = Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap 0 2) := rfl

/-- Second projection `Prod.snd : Fin 2 × Fin 3 → Fin 3` is an origami covering from
`lThreeDouble` to `lThree`. -/
theorem isCovering_lThreeDouble_snd : IsCovering lThreeDouble lThree Prod.snd :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Both positive (`≠ ⊥`) and negative (`≠ ⊤`) non-tautology witnesses for
`IsCovering.liftedZeroHolonomySubmodule` along a non-injective covering between `[Nontrivial]`
origamis. -/
theorem exists_nontrivial_liftedZeroHolonomy_mem_and_notMem :
    ∃ Sq_X Sq_M : Type, Nontrivial Sq_X ∧ Nontrivial Sq_M ∧
      ∃ (_ : Fintype Sq_X) (_ : Fintype Sq_M) (O_X : Origami Sq_X) (O_M : Origami Sq_M)
        (p : Sq_X → Sq_M) (hp : IsCovering O_X O_M p),
        ¬ Function.Injective p ∧
          (∃ x : O_X.Homology1 ℚ, x ≠ 0 ∧ x ∈ hp.liftedZeroHolonomySubmodule ℚ) ∧
          (∃ y : O_X.Homology1 ℚ, y ∉ hp.liftedZeroHolonomySubmodule ℚ) := by
  refine ⟨Fin 2 × Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    lThreeDouble, lThree, Prod.snd, isCovering_lThreeDouble_snd,
    fun hinj ↦ absurd (congrArg Prod.fst (@hinj (0, 0) (1, 0) rfl)) (by decide), ?_, ?_⟩
  · have hdim := isCovering_lThreeDouble_snd.finrank_liftedZeroHolonomySubmodule
      isConnected_lThree ℚ
    rw [genus_lThree] at hdim
    have hne : isCovering_lThreeDouble_snd.liftedZeroHolonomySubmodule ℚ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨x, hx0, hx⟩
  · let y : lThreeDouble.Homology1 ℚ :=
      ((isCovering_unitProjection lThree).comp isCovering_lThreeDouble_snd).homologyPullback ℚ
        ((homology1TrivialEquiv ℚ).symm ![1, 0])
    refine ⟨y, fun hy ↦ ?_⟩
    have hy0 := isCovering_lThreeDouble_snd.liftedZeroHolonomySubmodule_le_zeroHolonomySubmodule
      isConnected_lThree ℚ hy
    rw [mem_zeroHolonomySubmodule_iff] at hy0
    have hhol : lThreeDouble.holonomyMap ℚ
        ((isCovering_unitProjection lThreeDouble).homologyPullback ℚ
          ((homology1TrivialEquiv ℚ).symm ![1, 0])) 0 = 6 := by
      rw [← (isCovering_unitProjection lThreeDouble).holonomyMap_homologyPushforward ℚ,
        (isCovering_unitProjection lThreeDouble).homologyPushforward_homologyPullback
          isConnected_trivial () ℚ]
      have hcard : Fintype.card {s : Fin 2 × Fin 3 // unitProjection _ s = ()} = 6 := by decide
      rw [hcard, map_nsmul, trivial.holonomyMap_eq_trivialEquiv_comp_pushforward,
        IsCovering.homologyPushforward_id, LinearMap.comp_id, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      norm_num
    have hy_eq : y = (isCovering_unitProjection lThreeDouble).homologyPullback ℚ
        ((homology1TrivialEquiv ℚ).symm ![1, 0]) := rfl
    rw [hy_eq] at hy0; have h0 := congrFun hy0 0; rw [hhol] at h0; norm_num at h0

private def cpNegSpecialAut : FreeGroup.specialAutTwo :=
  (FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC) ^ 2

private lemma cpNegSpecialAut_of (i : Fin 2) :
    cpNegSpecialAut.1 (FreeGroup.of i) = (FreeGroup.of i)⁻¹ := by
  have hrot0 : (FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC).1 (FreeGroup.of 0) =
      FreeGroup.of 1 := by
    change FreeGroup.cpAutA (FreeGroup.cpAutB (FreeGroup.cpAutC (FreeGroup.of 0))) = _; simp
  have hrot1 : (FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC).1 (FreeGroup.of 1) =
      (FreeGroup.of 0)⁻¹ := by
    change FreeGroup.cpAutA (FreeGroup.cpAutB (FreeGroup.cpAutC (FreeGroup.of 1))) = _; simp
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · change ((FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC) *
        (FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC)).1 (FreeGroup.of 0) = _
    rw [Subgroup.coe_mul, MulAut.mul_apply, hrot0, hrot1]
  · change ((FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC) *
        (FreeGroup.cpGenA * FreeGroup.cpGenB * FreeGroup.cpGenC)).1 (FreeGroup.of 1) = _
    rw [Subgroup.coe_mul, MulAut.mul_apply, hrot1, map_inv, hrot0]

private lemma abMatrixTwo_cpNegSpecialAut : FreeGroup.abMatrixTwo cpNegSpecialAut.1 = -1 := by
  ext i j; rw [FreeGroup.abMatrixTwo_apply, cpNegSpecialAut_of]
  fin_cases i <;> fin_cases j <;> simp

private def twoElemSubgroup {G : Type*} [Group G] (a : G) (ha : a * a = 1) : Subgroup G where
  carrier := {1, a}
  one_mem' := Set.mem_insert 1 {a}
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · rw [mul_one]; exact Set.mem_insert 1 _
    · rw [one_mul]; exact Set.mem_insert_of_mem 1 rfl
    · rw [mul_one]; exact Set.mem_insert_of_mem 1 rfl
    · rw [ha]; exact Set.mem_insert 1 _
  inv_mem' := by
    rintro _ (rfl | rfl)
    · rw [inv_one]; exact Set.mem_insert 1 _
    · rw [inv_eq_of_mul_eq_one_right ha]; exact Set.mem_insert_of_mem 1 rfl

/-- Active non-vacuity witness for `IsCovering.exists_subgroupInvariant_isotropic_subspace`: along
the degree-$2$ covering `lThreeDouble → lThree` onto the genus-$2$ origami `lThree`, the lifted
hyperelliptic involution acts nontrivially in `lThreeDouble.Aff`, descends to an affine involution
acting as $-\mathrm{id}$ on $H_1^{(0)}(\mathrm{lThree}; \mathbb{Q})$, and admits a $1$-dimensional
invariant isotropic subspace in `liftedZeroHolonomySubmodule`. -/
theorem exists_nontrivial_isotropic_invariant_subspace_witness :
    ∃ Sq_X Sq_M : Type, Nontrivial Sq_X ∧ Nontrivial Sq_M ∧
      ∃ (_ : Fintype Sq_X) (_ : Fintype Sq_M) (O_X : Origami Sq_X) (O_M : Origami Sq_M)
        (p : Sq_X → Sq_M) (hp : IsCovering O_X O_M p) (f : O_X.Aff) (g : O_M.Aff)
        (E : Submodule ℚ (O_X.Homology1 ℚ)),
        ¬ Function.Injective p ∧ O_M.IsConnected ∧ 1 < O_M.genus ∧ f ≠ 1 ∧
          AffDescendsAlong O_X O_M p f g ∧
          (∀ β ∈ O_M.zeroHolonomySubmodule ℚ, O_M.affHomologyRep ℚ g β = -β) ∧
          E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule ℚ ∧ Module.finrank ℚ E = 1 ∧
          E.map (O_X.affHomologyRep ℚ f).toLinearMap = E ∧
          ∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm ℚ x y = 0 := by
  have hint_M : lThree.IsAffineIntertwining cpNegSpecialAut.1 1 := by
    rw [lThree.isAffineIntertwining_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [cpNegSpecialAut_of, map_inv, freeMonodromyHom_of_zero]; fin_cases s <;> decide
    · rw [cpNegSpecialAut_of, map_inv, freeMonodromyHom_of_one]; fin_cases s <;> decide
  have hint_X : lThreeDouble.IsAffineIntertwining cpNegSpecialAut.1 1 := by
    rw [lThreeDouble.isAffineIntertwining_iff]; refine ⟨fun ⟨a, s⟩ ↦ ?_, fun ⟨a, s⟩ ↦ ?_⟩
    · rw [cpNegSpecialAut_of, map_inv, freeMonodromyHom_of_zero, Equiv.Perm.one_apply]
      fin_cases a <;> fin_cases s <;> decide
    · rw [cpNegSpecialAut_of, map_inv, freeMonodromyHom_of_one, Equiv.Perm.one_apply]
      fin_cases a <;> fin_cases s <;> decide
  let xX : lThreeDouble.AffineLiftSubgroup := ⟨(cpNegSpecialAut, 1), hint_X⟩
  let xM : lThree.AffineLiftSubgroup := ⟨(cpNegSpecialAut, 1), hint_M⟩
  let f : lThreeDouble.Aff := lThreeDouble.affMk xX
  let g : lThree.Aff := lThree.affMk xM
  have hf_ne : f ≠ 1 := fun hf1 ↦ by
    have hd : (lThreeDouble.affDerivative f : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [hf1, map_one, Matrix.SpecialLinearGroup.coe_one]
    have hd' : (lThreeDouble.affDerivative f : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
      rw [lThreeDouble.affDerivative_affMk, FreeGroup.coe_specialAutTwoToSL,
        abMatrixTwo_cpNegSpecialAut]
    have h00 := congrFun (congrFun (hd.symm.trans hd') 0) 0; norm_num at h00
  have hd_fg : AffDescendsAlong lThreeDouble lThree Prod.snd f g :=
    ⟨xX, xM, rfl, rfl, rfl, fun _ ↦ rfl⟩
  have hg_neg : ∀ α : lThree.Homology1 ℚ, lThree.affHomologyRep ℚ g α = -α := by
    intro α; obtain ⟨z, rfl⟩ := lThree.surjective_homologyMk ℚ α
    rw [affHomologyRep_affMk_homologyMk, ← map_neg]; congr 1; ext ⟨s, i⟩
    have hz_bd : lThree.boundary1 ℚ z.1 = 0 := (lThree.mem_cycle1_iff ℚ z.1).mp z.2
    have hz1 := lThree.boundary1_apply ℚ z.1 1
    have hz2 := lThree.boundary1_apply ℚ z.1 2
    rw [hz_bd, Finsupp.zero_apply, show lThree.σa⁻¹ 1 = 0 by decide,
      show lThree.σb⁻¹ 1 = 1 by decide] at hz1
    rw [hz_bd, Finsupp.zero_apply, show lThree.σa⁻¹ 2 = 2 by decide,
      show lThree.σb⁻¹ 2 = 0 by decide] at hz2
    have hmap : ∀ (t : Fin 3) (j : Fin 2), lThree.affLiftChainMap ℚ xM z.1 (t, j) =
        -z.1 ((![lThree.σa, lThree.σb] j) t, j) := fun t j ↦ by
      have hlin : (Finsupp.lapply (R := ℚ) (t, j)).comp (lThree.affLiftChainMap ℚ xM) =
          -Finsupp.lapply (R := ℚ) ((![lThree.σa, lThree.σb] j) t, j) := by
        refine Finsupp.lhom_ext' fun ⟨u, k⟩ ↦ LinearMap.ext fun r ↦ ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affLiftChainMap_single, xM,
          cpNegSpecialAut_of, Equiv.Perm.one_apply, lThree.schreierChain_inv, map_inv,
          freeMonodromyHom_of, lThree.schreierChain_of, smul_neg, Finsupp.smul_single', mul_one,
          Finsupp.lapply_apply, Finsupp.coe_neg, Pi.neg_apply, LinearMap.neg_apply,
          Finsupp.single_apply, Prod.mk.injEq]
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · simp only [Matrix.cons_val_zero, and_true, lThree_σa, Equiv.swap_inv]
          by_cases h : (Equiv.swap (0 : Fin 3) 1) u = t
          · have h' : u = (Equiv.swap (0 : Fin 3) 1) t := h ▸ (Equiv.swap_apply_self 0 1 u).symm
            simp [h']
          · have h' : u ≠ (Equiv.swap (0 : Fin 3) 1) t :=
              fun hu ↦ h (hu ▸ Equiv.swap_apply_self 0 1 t)
            simp [h, h']
        · simp
        · simp
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, and_true, lThree_σb,
            Equiv.swap_inv]
          by_cases h : (Equiv.swap (0 : Fin 3) 2) u = t
          · have h' : u = (Equiv.swap (0 : Fin 3) 2) t := h ▸ (Equiv.swap_apply_self 0 2 u).symm
            simp [h']
          · have h' : u ≠ (Equiv.swap (0 : Fin 3) 2) t :=
              fun hu ↦ h (hu ▸ Equiv.swap_apply_self 0 2 t)
            simp [h, h']
      exact LinearMap.congr_fun hlin z.1
    rw [hmap s i, Submodule.coe_neg, Finsupp.coe_neg, Pi.neg_apply]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Matrix.cons_val_zero]
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by fin_cases s <;> decide) with rfl | rfl | rfl
      · rw [show lThree.σa 0 = 1 by decide]; linarith
      · rw [show lThree.σa 1 = 0 by decide]; linarith
      · rw [show lThree.σa 2 = 2 by decide]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by fin_cases s <;> decide) with rfl | rfl | rfl
      · rw [show lThree.σb 0 = 2 by decide]; linarith
      · rw [show lThree.σb 1 = 1 by decide]
      · rw [show lThree.σb 2 = 0 by decide]; linarith
  have hcp_sq : cpNegSpecialAut * cpNegSpecialAut = 1 :=
    Subtype.ext <| MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun i ↦ by
      change cpNegSpecialAut.1 (cpNegSpecialAut.1 (FreeGroup.of i)) = FreeGroup.of i
      rw [cpNegSpecialAut_of, map_inv, cpNegSpecialAut_of, inv_inv]
  have hsq : ∀ {Sq : Type} {O : Origami Sq} (h : O.IsAffineIntertwining cpNegSpecialAut.1 1),
      O.affMk ⟨(cpNegSpecialAut, 1), h⟩ * O.affMk ⟨(cpNegSpecialAut, 1), h⟩ = 1 :=
    fun {Sq O} h ↦ by
      have hlift : (⟨(cpNegSpecialAut, 1), h⟩ : O.AffineLiftSubgroup) *
          ⟨(cpNegSpecialAut, 1), h⟩ = 1 :=
        Subtype.ext (Prod.ext hcp_sq (mul_one (1 : Equiv.Perm Sq)))
      rw [← map_mul, hlift, map_one]
  let H := twoElemSubgroup f (hsq hint_X)
  let Γ := twoElemSubgroup g (hsq hint_M)
  have hdesc_H : ∀ f' ∈ H, ∃ g' ∈ Γ, AffDescendsAlong lThreeDouble lThree Prod.snd f' g' := by
    rintro _ (rfl | rfl)
    · exact ⟨1, Γ.one_mem, affDescendsAlong_one lThreeDouble lThree Prod.snd⟩
    · exact ⟨g, Set.mem_insert_of_mem 1 rfl, hd_fg⟩
  have hact_Γ : ∀ g' ∈ Γ,
      (∀ β ∈ lThree.zeroHolonomySubmodule ℚ, lThree.affHomologyRep ℚ g' β = β) ∨
        (∀ β ∈ lThree.zeroHolonomySubmodule ℚ, lThree.affHomologyRep ℚ g' β = -β) := by
    rintro _ (rfl | rfl)
    · left; intro β _; simp
    · right; intro β _; exact hg_neg β
  obtain ⟨E, hE_ne, hEW, hdimE, hinvE, hisoE, -⟩ :=
    isCovering_lThreeDouble_snd.exists_subgroupInvariant_isotropic_subspace
      isConnected_lThree ℚ H Γ hdesc_H hact_Γ (r := 1) le_rfl (by rw [genus_lThree])
  refine ⟨Fin 2 × Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    lThreeDouble, lThree, Prod.snd, isCovering_lThreeDouble_snd, f, g, E,
    fun hinj ↦ absurd (congrArg Prod.fst (@hinj (0, 0) (1, 0) rfl)) (by decide),
    isConnected_lThree, by rw [genus_lThree]; decide, hf_ne, hd_fg, fun β _ ↦ hg_neg β,
    hE_ne, hEW, hdimE, hinvE f (Set.mem_insert_of_mem 1 rfl), hisoE⟩

end Witnesses

end Origami

end Dynamics
