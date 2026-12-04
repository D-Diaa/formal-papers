module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

import PaperLib.GroupTheory.Quotient.Hopfian
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Grothendieck's Problem, Profinite Equivalences, and Grothendieck Pairs

In 1970 Grothendieck asked whether an injective homomorphism $f : G \to H$ of finitely presented
residually finite groups whose induced continuous homomorphism $\widehat{f} : \widehat{G} \to
\widehat{H}$ on profinite completions is an isomorphism must itself be an isomorphism. A
homomorphism $f : G \to H$ that is injective, induces a bijection on profinite completions, and
fails to be surjective is called a *Grothendieck pair*, and its image in $H$ is a *Grothendieck
subgroup*; a group $G$ admitting no Grothendieck pair with codomain $G$ (equivalently, no proper
Grothendieck subgroup) is *Grothendieck rigid*.

This module develops the general theory of induced maps on profinite completions, profinite
equivalences, Grothendieck pairs, Grothendieck subgroups, and Grothendieck rigidity on top of
`ProfiniteGrp.ProfiniteCompletion` and `TauCeti.ProfiniteCompletion`:

1. **Functoriality and topological isomorphism**: `MonoidHom.profiniteCompletionMap` sends
   $f : G \to H$ to $\widehat{f} : \widehat{G} \to \widehat{H}$, commutes with `etaFn`, respects
   identities and compositions, and upgrades to `Group.IsProfiniteEquivalence.continuousMulEquiv`
   whenever $f$ is a profinite equivalence (`Group.IsProfiniteEquivalence`).
2. **Subgroup-lattice characterizations and residual finiteness transfer**: surjectivity of
   $\widehat{f}$ is characterized by density in every finite quotient ($f(G) \cdot N = H$ for all
   finite-index normal $N \trianglelefteq H$), injectivity of $\widehat{f}$ is characterized by
   cofinality of pulled-back finite-index normal subgroups, and injectivity and residual finiteness
   transfer across profinite equivalences and embeddings.
3. **Grothendieck rigidity of finite and finitely generated abelian groups, and non-rigidity
   witnesses**: finite target groups and finitely generated commutative target groups are
   Grothendieck rigid (indeed, surjectivity of $\widehat{f}$ alone forces surjectivity of $f$),
   finite domain groups admit no Grothendieck pair into residually finite targets, whereas the
   canonical inclusion $\mathbb{Z} \hookrightarrow \mathbb{Z} \times \mathbb{Q}$ (and
   $\mathbb{Z}/2\mathbb{Z} \hookrightarrow \mathbb{Z}/2\mathbb{Z} \times \mathbb{Q}$) exhibits an
   explicit Grothendieck pair because $\mathbb{Q}$ has no nontrivial finite quotients.

## Main declarations

- `MonoidHom.profiniteCompletionMap`: the continuous homomorphism
  $\widehat{f} : \widehat{G} \to \widehat{H}$ induced by $f : G \to H$.
- `Group.IsProfiniteEquivalence`, `Group.IsProfiniteEquivalence.continuousMulEquiv`: homomorphisms
  inducing a bijection (hence a topological group isomorphism) on profinite completions.
- `Group.IsGrothendieckPair`, `Subgroup.IsGrothendieckSubgroup`, `Group.IsGrothendieckRigid`:
  Grothendieck pairs, Grothendieck subgroups, and Grothendieck rigidity.
- `MonoidHom.profiniteCompletionMap_surjective_iff`,
  `MonoidHom.profiniteCompletionMap_surjective_iff_forall_surjective`,
  `MonoidHom.profiniteCompletionMap_injective_iff`: finite-index normal subgroup criteria for
  surjectivity and injectivity of $\widehat{f}$.
- `MonoidHom.injective_of_profiniteCompletionMap_injective`,
  `CommGroup.residuallyFinite_of_fg`: transfer of injectivity across profinite equivalences, and
  residual finiteness of finitely generated commutative groups.
- `Group.isGrothendieckRigid_of_finite`, `Group.not_isGrothendieckPair_of_finite_right`,
  `Group.not_isGrothendieckPair_of_finite_left_of_residuallyFinite`,
  `CommGroup.isGrothendieckRigid_of_fg`: Grothendieck rigidity of finite groups and finitely
  generated commutative groups.
- `Group.isGrothendieckRigid_multiplicative_int`,
  `Group.isGrothendieckPair_inl_multiplicative_int_rat`,
  `Group.isGrothendieckSubgroup_range_inl_multiplicative_int_rat`,
  `Group.not_isGrothendieckRigid_multiplicative_int_prod_rat`: domain-authentic `[Nontrivial]`
  positive and negative witnesses.
-/

public section

open CategoryTheory

universe u

namespace MonoidHom

section ProfiniteCompletionMap

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- The continuous group homomorphism $\widehat{f} : \widehat{G} \to \widehat{H}$ on profinite
completions induced functorially by a group homomorphism $f : G \to H$. -/
noncomputable def profiniteCompletionMap (f : G →* H) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) :=
  (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f)).hom

/-- Definitional unfolding of `MonoidHom.profiniteCompletionMap` in terms of the profinite
completion functor `ProfiniteGrp.profiniteCompletion`. -/
lemma profiniteCompletionMap_def (f : G →* H) :
    f.profiniteCompletionMap = (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f)).hom := by
  rfl

/-- Compatibility of `MonoidHom.profiniteCompletionMap` with the canonical map `etaFn` into the
profinite completion: $\widehat{f}(\eta_G(g)) = \eta_H(f(g))$. -/
@[simp, grind =]
lemma profiniteCompletionMap_etaFn (f : G →* H) (g : G) :
    f.profiniteCompletionMap (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g) :=
  ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta
      (GrpCat.ofHom f ≫ ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H))) g

/-- The induced map on profinite completions of the identity homomorphism is the identity
continuous homomorphism. -/
@[simp, grind =]
lemma profiniteCompletionMap_id :
    (MonoidHom.id G).profiniteCompletionMap =
      ContinuousMonoidHom.id (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHom_ext G fun g ↦ by
    rw [profiniteCompletionMap_etaFn]
    rfl

/-- Pointwise evaluation of `(MonoidHom.id G).profiniteCompletionMap`. -/
lemma profiniteCompletionMap_id_apply
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    (MonoidHom.id G).profiniteCompletionMap x = x := by
  rw [profiniteCompletionMap_id, ContinuousMonoidHom.coe_id, id_eq]

/-- Functoriality of `MonoidHom.profiniteCompletionMap` under composition of group
homomorphisms. -/
@[simp, grind =]
lemma profiniteCompletionMap_comp (g : H →* K) (f : G →* H) :
    (g.comp f).profiniteCompletionMap =
      g.profiniteCompletionMap.comp f.profiniteCompletionMap :=
  TauCeti.ProfiniteCompletion.continuousMonoidHom_ext G fun x ↦ by
    simp only [profiniteCompletionMap_etaFn, comp_apply, ContinuousMonoidHom.coe_comp,
      Function.comp_apply]

/-- Pointwise functoriality of `MonoidHom.profiniteCompletionMap` under composition. -/
lemma profiniteCompletionMap_comp_apply (g : H →* K) (f : G →* H)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    (g.comp f).profiniteCompletionMap x =
      g.profiniteCompletionMap (f.profiniteCompletionMap x) := by
  rw [profiniteCompletionMap_comp, ContinuousMonoidHom.coe_comp, Function.comp_apply]

private lemma coordinateHom_profiniteCompletionMap (f : G →* H) (N : FiniteIndexNormalSubgroup H)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    TauCeti.ProfiniteCompletion.coordinateHom H N (f.profiniteCompletionMap x) =
      QuotientGroup.map (N.comap f).toSubgroup N.toSubgroup f
        (FiniteIndexNormalSubgroup.toSubgroup_comap f N).le
        (TauCeti.ProfiniteCompletion.coordinateHom G (N.comap f) x) := by
  let : TopologicalSpace (H ⧸ N.toSubgroup) := ⊥
  have : DiscreteTopology (H ⧸ N.toSubgroup) := ⟨rfl⟩
  let : TopologicalSpace (G ⧸ (N.comap f).toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ (N.comap f).toSubgroup) := ⟨rfl⟩
  have hl : Continuous fun z ↦
      TauCeti.ProfiniteCompletion.coordinateHom H N (f.profiniteCompletionMap z) :=
    (TauCeti.ProfiniteCompletion.continuous_coordinateHom H N).comp
      f.profiniteCompletionMap.continuous
  have hr : Continuous fun z ↦
      QuotientGroup.map (N.comap f).toSubgroup N.toSubgroup f
        (FiniteIndexNormalSubgroup.toSubgroup_comap f N).le
        (TauCeti.ProfiniteCompletion.coordinateHom G (N.comap f) z) :=
    continuous_of_discreteTopology.comp
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom G (N.comap f))
  exact congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).equalizer
    hl hr (funext fun g ↦ by
      simp only [Function.comp_apply, profiniteCompletionMap_etaFn,
        TauCeti.ProfiniteCompletion.coordinateHom_etaFn]
      rfl)) x

/-- Surjectivity of $\widehat{f} : \widehat{G} \to \widehat{H}$ is equivalent to surjectivity of
the composite $G \xrightarrow{f} H \to H / N$ onto every finite-index normal quotient of $H$. -/
theorem profiniteCompletionMap_surjective_iff_forall_surjective (f : G →* H) :
    Function.Surjective f.profiniteCompletionMap ↔
      ∀ N : FiniteIndexNormalSubgroup H,
        Function.Surjective ((QuotientGroup.mk' N.toSubgroup).comp f) := by
  constructor
  · intro hf N q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hf (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h)
    obtain ⟨g, hg⟩ :=
      QuotientGroup.mk_surjective (TauCeti.ProfiniteCompletion.coordinateHom G (N.comap f) x)
    refine ⟨g, ?_⟩
    have hcoord := f.coordinateHom_profiniteCompletionMap N x
    rw [hx, TauCeti.ProfiniteCompletion.coordinateHom_etaFn, ← hg, QuotientGroup.map_mk] at hcoord
    exact hcoord.symm
  · intro h
    refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange G
      f.profiniteCompletionMap fun z ↦ closure_minimal ?_ isClosed_closure
        ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of H)) z)
    rintro w ⟨y, rfl⟩
    rw [mem_closure_iff]
    intro V hV hyV
    have hWopen :
        IsOpen ((fun u ↦ ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) y * u) ⁻¹' V) :=
      hV.preimage (continuous_const.mul continuous_id)
    have hWone : (1 : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) ∈
        (fun u ↦ ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) y * u) ⁻¹' V := by
      simpa using hyV
    obtain ⟨U, hUW⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen hWone
    let N : FiniteIndexNormalSubgroup H :=
      U.toFiniteIndexNormalSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H)).hom
    obtain ⟨g, hg⟩ := h N (QuotientGroup.mk y)
    have hmemN : y⁻¹ * f g ∈ N.toSubgroup := QuotientGroup.eq.mp hg.symm
    have hmemU : (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) y)⁻¹ *
        ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g) ∈ (U : Set _) := by
      have hU' : (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H)).hom (y⁻¹ * f g) ∈
          U.toSubgroup := hmemN
      rw [map_mul, map_inv] at hU'
      exact hU'
    have hfgV : ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g) ∈ V := by
      simpa [Set.mem_preimage, mul_inv_cancel_left] using hUW hmemU
    exact ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g), hfgV, g,
      f.profiniteCompletionMap_etaFn g⟩

/-- Surjectivity of $\widehat{f} : \widehat{G} \to \widehat{H}$ is equivalent to
$\mathrm{im}(f) \sqcup N = \top$ for every finite-index normal subgroup $N$ of $H$. -/
theorem profiniteCompletionMap_surjective_iff (f : G →* H) :
    Function.Surjective f.profiniteCompletionMap ↔
      ∀ N : FiniteIndexNormalSubgroup H, f.range ⊔ N.toSubgroup = ⊤ := by
  rw [f.profiniteCompletionMap_surjective_iff_forall_surjective]
  refine forall_congr' fun N ↦ ?_
  let π := QuotientGroup.mk' N.toSubgroup
  constructor
  · intro hsurj
    rw [Subgroup.eq_top_iff']
    intro y
    obtain ⟨g, hg⟩ := hsurj (QuotientGroup.mk y)
    have hmem : (f g)⁻¹ * y ∈ N.toSubgroup := QuotientGroup.eq.mp hg
    have hprod : f g * ((f g)⁻¹ * y) ∈ f.range ⊔ N.toSubgroup :=
      Subgroup.mul_mem_sup ⟨g, rfl⟩ hmem
    rwa [mul_inv_cancel_left] at hprod
  · intro htop
    rw [← range_eq_top]
    have hmap := congrArg (Subgroup.map π) htop
    have hker : Subgroup.map π N.toSubgroup = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have htop' : Subgroup.map π ⊤ = ⊤ := by
      rw [← MonoidHom.range_eq_map, range_eq_top]
      exact QuotientGroup.mk'_surjective N.toSubgroup
    rw [Subgroup.map_sup, ← MonoidHom.range_comp, hker, sup_bot_eq, htop'] at hmap
    exact hmap

/-- Injectivity of $\widehat{f} : \widehat{G} \to \widehat{H}$ is equivalent to every finite-index
normal subgroup $M$ of $G$ containing the preimage $f^{-1}(N)$ of some finite-index normal subgroup
$N$ of $H$. -/
theorem profiniteCompletionMap_injective_iff (f : G →* H) :
    Function.Injective f.profiniteCompletionMap ↔
      ∀ M : FiniteIndexNormalSubgroup G, ∃ N : FiniteIndexNormalSubgroup H, N.comap f ≤ M := by
  constructor
  · intro hf M
    let : TopologicalSpace (G ⧸ M.toSubgroup) := ⊥
    have : DiscreteTopology (G ⧸ M.toSubgroup) := ⟨rfl⟩
    let V : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
      TauCeti.ProfiniteCompletion.coordinateHom G M ⁻¹' {1}
    have hVopen : IsOpen V :=
      (isOpen_discrete ({1} : Set (G ⧸ M.toSubgroup))).preimage
        (TauCeti.ProfiniteCompletion.continuous_coordinateHom G M)
    have hVc_compact : IsCompact (f.profiniteCompletionMap '' Vᶜ) :=
      hVopen.isClosed_compl.isCompact.image f.profiniteCompletionMap.continuous
    have hWopen : IsOpen (f.profiniteCompletionMap '' Vᶜ)ᶜ := hVc_compact.isClosed.isOpen_compl
    have hWone : (1 : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) ∈
        (f.profiniteCompletionMap '' Vᶜ)ᶜ := by
      rintro ⟨x, hxVc, hx1⟩
      have hx_eq : x = 1 := hf (hx1.trans (map_one f.profiniteCompletionMap).symm)
      exact hxVc (show x ∈ V by rw [hx_eq]; exact map_one _)
    obtain ⟨U, hUW⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen hWone
    refine ⟨U.toFiniteIndexNormalSubgroup.comap
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H)).hom, fun g hg ↦ ?_⟩
    have hgU : f.profiniteCompletionMap (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) ∈
        (U : Set _) := by
      rw [f.profiniteCompletionMap_etaFn]
      exact hg
    have hgV : ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈ V := by
      by_contra hgVc
      exact hUW hgU ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g, hgVc, rfl⟩
    have hmk : (QuotientGroup.mk g : G ⧸ M.toSubgroup) = 1 := by
      simpa [V] using hgV
    exact (QuotientGroup.eq_one_iff g).mp hmk
  · intro h
    refine
      TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
        G f.profiniteCompletionMap fun M ↦ ?_
    obtain ⟨N, hNM⟩ := h M
    let : TopologicalSpace (H ⧸ N.toSubgroup) := ⊥
    have : DiscreteTopology (H ⧸ N.toSubgroup) := ⟨rfl⟩
    have hopen : IsOpen (TauCeti.ProfiniteCompletion.coordinateHom H N ⁻¹' {1}) :=
      (isOpen_discrete ({1} : Set (H ⧸ N.toSubgroup))).preimage
        (TauCeti.ProfiniteCompletion.continuous_coordinateHom H N)
    refine ⟨TauCeti.ProfiniteCompletion.coordinateHom H N ⁻¹' {1},
      hopen.mem_nhds (map_one _), fun g hg ↦ hNM ?_⟩
    have hmk : (QuotientGroup.mk (f g) : H ⧸ N.toSubgroup) = 1 := by
      simpa [profiniteCompletionMap_etaFn] using hg
    exact (QuotientGroup.eq_one_iff (f g)).mp hmk

/-- If $G$ is residually finite and the induced map $\widehat{f} : \widehat{G} \to \widehat{H}$ on
profinite completions is injective, then $f : G \to H$ is injective. -/
theorem injective_of_profiniteCompletionMap_injective [Group.ResiduallyFinite G] {f : G →* H}
    (hf : Function.Injective f.profiniteCompletionMap) : Function.Injective f := by
  have heta : Function.Injective (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (GrpCat.of G)).mpr
      inferInstance
  intro g₁ g₂ hfg
  apply heta
  apply hf
  rw [profiniteCompletionMap_etaFn, profiniteCompletionMap_etaFn, hfg]

/-- If the codomain $H$ is finite and $\widehat{f} : \widehat{G} \to \widehat{H}$ is surjective,
then $f : G \to H$ is itself surjective. -/
theorem surjective_of_profiniteCompletionMap_surjective_of_finite [Finite H] {f : G →* H}
    (hf : Function.Surjective f.profiniteCompletionMap) : Function.Surjective f := by
  let : (⊥ : Subgroup H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have htop := (f.profiniteCompletionMap_surjective_iff.mp hf)
    (FiniteIndexNormalSubgroup.ofSubgroup (⊥ : Subgroup H))
  rw [FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup, sup_bot_eq, range_eq_top] at htop
  exact htop

end ProfiniteCompletionMap

section DivisibleRat

/-- Every group homomorphism from the divisible group `Multiplicative ℚ` to a finite group is
trivial. -/
theorem eq_one_of_multiplicative_rat {Q : Type*} [Group Q] [Finite Q]
    (φ : Multiplicative ℚ →* Q) : φ = 1 := by
  refine MonoidHom.ext fun x ↦ ?_
  let q : ℚ := Multiplicative.toAdd x
  let n : ℕ := Nat.card Q
  have hn_pos : 0 < n := Nat.card_pos
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hq : q = n • (q / n) := by
    rw [nsmul_eq_mul, mul_div_cancel₀ q hn_ne]
  have hx : x = Multiplicative.ofAdd (q / n) ^ n := by
    rw [← ofAdd_nsmul, ← hq, ofAdd_toAdd]
  rw [hx, map_pow, pow_card_eq_one', MonoidHom.one_apply]

end DivisibleRat

end MonoidHom


namespace Group

section ProfiniteEquivalence

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- A group homomorphism $f : G \to H$ is a *profinite equivalence* if the induced continuous
homomorphism $\widehat{f} : \widehat{G} \to \widehat{H}$ on profinite completions is bijective. -/
def IsProfiniteEquivalence (f : G →* H) : Prop :=
  Function.Bijective f.profiniteCompletionMap

/-- Definitional unfolding of `Group.IsProfiniteEquivalence`. -/
lemma isProfiniteEquivalence_def (f : G →* H) :
    IsProfiniteEquivalence f = Function.Bijective f.profiniteCompletionMap := by
  rfl

/-- Logical characterization of `Group.IsProfiniteEquivalence` by bijectivity of
`f.profiniteCompletionMap`. -/
@[grind =]
lemma isProfiniteEquivalence_iff {f : G →* H} :
    IsProfiniteEquivalence f ↔ Function.Bijective f.profiniteCompletionMap := by
  rfl

/-- A profinite equivalence induces a bijective map on profinite completions. -/
lemma IsProfiniteEquivalence.bijective {f : G →* H} (hf : IsProfiniteEquivalence f) :
    Function.Bijective f.profiniteCompletionMap :=
  hf

/-- A profinite equivalence induces an injective map on profinite completions. -/
lemma IsProfiniteEquivalence.injective {f : G →* H} (hf : IsProfiniteEquivalence f) :
    Function.Injective f.profiniteCompletionMap :=
  hf.1

/-- A profinite equivalence induces a surjective map on profinite completions. -/
lemma IsProfiniteEquivalence.surjective {f : G →* H} (hf : IsProfiniteEquivalence f) :
    Function.Surjective f.profiniteCompletionMap :=
  hf.2

/-- A profinite equivalence out of a residually finite group is injective. -/
theorem IsProfiniteEquivalence.injective_of_residuallyFinite [ResiduallyFinite G] {f : G →* H}
    (hf : IsProfiniteEquivalence f) : Function.Injective f :=
  f.injective_of_profiniteCompletionMap_injective hf.injective

/-- The topological group isomorphism $\widehat{G} \simeq_{\mathrm{top}} \widehat{H}$ induced by a
profinite equivalence $f : G \to H$, obtained because a continuous bijection from a compact group
to a Hausdorff group is a homeomorphism. -/
noncomputable def IsProfiniteEquivalence.continuousMulEquiv {f : G →* H}
    (hf : IsProfiniteEquivalence f) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) :=
  ContinuousMulEquiv.mk (MulEquiv.ofBijective f.profiniteCompletionMap hf.bijective)
    f.profiniteCompletionMap.continuous
    (f.profiniteCompletionMap.continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective f.profiniteCompletionMap hf.bijective).toEquiv))

/-- Definitional unfolding of `Group.IsProfiniteEquivalence.continuousMulEquiv`. -/
lemma IsProfiniteEquivalence.continuousMulEquiv_def {f : G →* H}
    (hf : IsProfiniteEquivalence f) :
    hf.continuousMulEquiv =
      ContinuousMulEquiv.mk (MulEquiv.ofBijective f.profiniteCompletionMap hf.bijective)
        f.profiniteCompletionMap.continuous
        (f.profiniteCompletionMap.continuous.continuous_symm_of_equiv_compact_to_t2
          (f := (MulEquiv.ofBijective f.profiniteCompletionMap hf.bijective).toEquiv)) := by
  rfl

/-- Forward evaluation of `Group.IsProfiniteEquivalence.continuousMulEquiv` agrees with
`MonoidHom.profiniteCompletionMap`. -/
@[simp, grind =]
lemma IsProfiniteEquivalence.continuousMulEquiv_apply {f : G →* H}
    (hf : IsProfiniteEquivalence f)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    hf.continuousMulEquiv x = f.profiniteCompletionMap x := by
  rfl

/-- Evaluation of `Group.IsProfiniteEquivalence.continuousMulEquiv` on the canonical image of an
element $g \in G$. -/
lemma IsProfiniteEquivalence.continuousMulEquiv_etaFn {f : G →* H}
    (hf : IsProfiniteEquivalence f) (g : G) :
    hf.continuousMulEquiv (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g) :=
  f.profiniteCompletionMap_etaFn g

/-- Applying `f.profiniteCompletionMap` after `hf.continuousMulEquiv.symm` is the identity on
$\widehat{H}$. -/
@[simp, grind =]
lemma IsProfiniteEquivalence.profiniteCompletionMap_continuousMulEquiv_symm {f : G →* H}
    (hf : IsProfiniteEquivalence f)
    (y : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :
    f.profiniteCompletionMap (hf.continuousMulEquiv.symm y) = y :=
  hf.continuousMulEquiv.apply_symm_apply y

/-- Applying `hf.continuousMulEquiv.symm` after `f.profiniteCompletionMap` is the identity on
$\widehat{G}$. -/
@[simp, grind =]
lemma IsProfiniteEquivalence.continuousMulEquiv_symm_profiniteCompletionMap {f : G →* H}
    (hf : IsProfiniteEquivalence f)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    hf.continuousMulEquiv.symm (f.profiniteCompletionMap x) = x :=
  hf.continuousMulEquiv.symm_apply_apply x

/-- Inverse evaluation of `Group.IsProfiniteEquivalence.continuousMulEquiv` on the canonical image
of $f(g) \in H$ recovers the canonical image of $g \in G$. -/
@[simp, grind =]
lemma IsProfiniteEquivalence.continuousMulEquiv_symm_etaFn {f : G →* H}
    (hf : IsProfiniteEquivalence f) (g : G) :
    hf.continuousMulEquiv.symm (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) (f g)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g := by
  rw [← f.profiniteCompletionMap_etaFn g, hf.continuousMulEquiv_symm_profiniteCompletionMap]

variable (G) in
/-- The identity homomorphism on a group $G$ is a profinite equivalence. -/
theorem IsProfiniteEquivalence.id :
    IsProfiniteEquivalence (MonoidHom.id G) := by
  rw [isProfiniteEquivalence_iff, MonoidHom.profiniteCompletionMap_id]
  exact Function.bijective_id

/-- The composition of two profinite equivalences is a profinite equivalence. -/
theorem IsProfiniteEquivalence.comp {g : H →* K} {f : G →* H}
    (hg : IsProfiniteEquivalence g) (hf : IsProfiniteEquivalence f) :
    IsProfiniteEquivalence (g.comp f) := by
  rw [isProfiniteEquivalence_iff, MonoidHom.profiniteCompletionMap_comp]
  exact hg.bijective.comp hf.bijective

/-- Two-out-of-three property for profinite equivalences (left factor): if $g \circ f$ and $g$ are
profinite equivalences, then $f$ is a profinite equivalence. -/
theorem IsProfiniteEquivalence.of_comp_left {g : H →* K} {f : G →* H}
    (hgf : IsProfiniteEquivalence (g.comp f)) (hg : IsProfiniteEquivalence g) :
    IsProfiniteEquivalence f := by
  rw [isProfiniteEquivalence_iff] at hgf ⊢
  rw [MonoidHom.profiniteCompletionMap_comp] at hgf
  exact (Function.Bijective.of_comp_iff' hg.bijective _).mp hgf

/-- Two-out-of-three property for profinite equivalences (right factor): if $g \circ f$ and $f$ are
profinite equivalences, then $g$ is a profinite equivalence. -/
theorem IsProfiniteEquivalence.of_comp_right {g : H →* K} {f : G →* H}
    (hgf : IsProfiniteEquivalence (g.comp f)) (hf : IsProfiniteEquivalence f) :
    IsProfiniteEquivalence g := by
  rw [isProfiniteEquivalence_iff] at hgf ⊢
  rw [MonoidHom.profiniteCompletionMap_comp] at hgf
  exact (Function.Bijective.of_comp_iff _ hf.bijective).mp hgf

/-- Postcomposing with a profinite equivalence preserves and reflects profinite equivalences. -/
lemma IsProfiniteEquivalence.comp_iff_left {g : H →* K} {f : G →* H}
    (hg : IsProfiniteEquivalence g) :
    IsProfiniteEquivalence (g.comp f) ↔ IsProfiniteEquivalence f :=
  ⟨fun hgf ↦ hgf.of_comp_left hg, hg.comp⟩

/-- Precomposing with a profinite equivalence preserves and reflects profinite equivalences. -/
lemma IsProfiniteEquivalence.comp_iff_right {g : H →* K} {f : G →* H}
    (hf : IsProfiniteEquivalence f) :
    IsProfiniteEquivalence (g.comp f) ↔ IsProfiniteEquivalence g :=
  ⟨fun hgf ↦ hgf.of_comp_right hf, fun hg ↦ hg.comp hf⟩

/-- Every group isomorphism $e : G \simeq_* H$ is a profinite equivalence. -/
theorem _root_.MulEquiv.isProfiniteEquivalence (e : G ≃* H) :
    IsProfiniteEquivalence e.toMonoidHom := by
  rw [isProfiniteEquivalence_iff]
  have h₁ : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext g
    exact e.symm_apply_apply g
  have h₂ : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    ext h
    exact e.apply_symm_apply h
  refine Function.bijective_iff_has_inverse.mpr ⟨e.symm.toMonoidHom.profiniteCompletionMap, ?_, ?_⟩
  · intro x
    rw [← MonoidHom.profiniteCompletionMap_comp_apply, h₁,
      MonoidHom.profiniteCompletionMap_id_apply]
  · intro y
    rw [← MonoidHom.profiniteCompletionMap_comp_apply, h₂,
      MonoidHom.profiniteCompletionMap_id_apply]

/-- A group homomorphism $f : G \to H$ is a *Grothendieck pair* if $f$ is injective, $f$ is a
profinite equivalence, and $f$ is not surjective. -/
def IsGrothendieckPair (f : G →* H) : Prop :=
  Function.Injective f ∧ IsProfiniteEquivalence f ∧ ¬ Function.Surjective f

/-- Definitional unfolding of `Group.IsGrothendieckPair`. -/
lemma isGrothendieckPair_def (f : G →* H) :
    IsGrothendieckPair f =
      (Function.Injective f ∧ IsProfiniteEquivalence f ∧ ¬ Function.Surjective f) := by
  rfl

/-- Logical characterization of `Group.IsGrothendieckPair`. -/
@[grind =]
lemma isGrothendieckPair_iff {f : G →* H} :
    IsGrothendieckPair f ↔
      Function.Injective f ∧ IsProfiniteEquivalence f ∧ ¬ Function.Surjective f := by
  rfl

/-- The underlying homomorphism of a Grothendieck pair is injective. -/
lemma IsGrothendieckPair.injective {f : G →* H} (hf : IsGrothendieckPair f) :
    Function.Injective f :=
  hf.1

/-- The underlying homomorphism of a Grothendieck pair is a profinite equivalence. -/
lemma IsGrothendieckPair.isProfiniteEquivalence {f : G →* H} (hf : IsGrothendieckPair f) :
    IsProfiniteEquivalence f :=
  hf.2.1

/-- The underlying homomorphism of a Grothendieck pair is not surjective. -/
lemma IsGrothendieckPair.not_surjective {f : G →* H} (hf : IsGrothendieckPair f) :
    ¬ Function.Surjective f :=
  hf.2.2

/-- No group isomorphism $e : G \simeq_* H$ is a Grothendieck pair. -/
theorem _root_.MulEquiv.not_isGrothendieckPair (e : G ≃* H) :
    ¬ IsGrothendieckPair e.toMonoidHom :=
  fun h ↦ h.not_surjective e.surjective

end ProfiniteEquivalence

end Group


namespace Subgroup

section GrothendieckSubgroup

variable {G H : Type u} [Group G] [Group H]

/-- A subgroup $K \le G$ is a *Grothendieck subgroup* if its canonical inclusion $K \hookrightarrow
G$ forms a Grothendieck pair. -/
def IsGrothendieckSubgroup (K : Subgroup G) : Prop :=
  Group.IsGrothendieckPair K.subtype

/-- Definitional unfolding of `Subgroup.IsGrothendieckSubgroup`. -/
lemma isGrothendieckSubgroup_def (K : Subgroup G) :
    K.IsGrothendieckSubgroup = Group.IsGrothendieckPair K.subtype := by
  rfl

/-- Logical characterization of `Subgroup.IsGrothendieckSubgroup` in terms of
`Group.IsGrothendieckPair`. -/
@[grind =]
lemma isGrothendieckSubgroup_iff {K : Subgroup G} :
    K.IsGrothendieckSubgroup ↔ Group.IsGrothendieckPair K.subtype := by
  rfl

/-- A subgroup $K \le G$ is a Grothendieck subgroup if and only if the inclusion
$K \hookrightarrow G$ is a profinite equivalence and $K \ne \top$. -/
lemma isGrothendieckSubgroup_iff_isProfiniteEquivalence_and_ne_top {K : Subgroup G} :
    K.IsGrothendieckSubgroup ↔ Group.IsProfiniteEquivalence K.subtype ∧ K ≠ ⊤ := by
  rw [isGrothendieckSubgroup_iff, Group.isGrothendieckPair_iff, ← MonoidHom.range_eq_top,
    range_subtype]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨subtype_injective K, h.1, h.2⟩⟩

/-- For a Grothendieck subgroup $K \le G$, the inclusion $K \hookrightarrow G$ is a profinite
equivalence. -/
lemma IsGrothendieckSubgroup.isProfiniteEquivalence {K : Subgroup G}
    (hK : K.IsGrothendieckSubgroup) : Group.IsProfiniteEquivalence K.subtype :=
  hK.2.1

/-- Every Grothendieck subgroup $K \le G$ is a proper subgroup ($K \ne \top$). -/
lemma IsGrothendieckSubgroup.ne_top {K : Subgroup G} (hK : K.IsGrothendieckSubgroup) :
    K ≠ ⊤ :=
  (isGrothendieckSubgroup_iff_isProfiniteEquivalence_and_ne_top.mp hK).2

variable (G) in
/-- The improper subgroup $\top \le G$ is never a Grothendieck subgroup. -/
lemma not_isGrothendieckSubgroup_top :
    ¬ (⊤ : Subgroup G).IsGrothendieckSubgroup :=
  fun h ↦ h.ne_top rfl

/-- An injective homomorphism $f : G \to H$ is a Grothendieck pair if and only if its range
$\mathrm{im}(f) \le H$ is a Grothendieck subgroup of $H$. -/
theorem _root_.MonoidHom.isGrothendieckSubgroup_range_iff_of_injective {f : G →* H}
    (hf : Function.Injective f) :
    f.range.IsGrothendieckSubgroup ↔ Group.IsGrothendieckPair f := by
  let e : G ≃* f.range := MonoidHom.ofInjective hf
  have hcomp : f = f.range.subtype.comp e.toMonoidHom := by
    ext x
    rfl
  have hequiv : Group.IsProfiniteEquivalence f ↔ Group.IsProfiniteEquivalence f.range.subtype := by
    rw [hcomp]
    exact e.isProfiniteEquivalence.comp_iff_right
  rw [isGrothendieckSubgroup_iff_isProfiniteEquivalence_and_ne_top, Group.isGrothendieckPair_iff,
    ← hequiv, ← MonoidHom.range_eq_top]
  exact ⟨fun h ↦ ⟨hf, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

end GrothendieckSubgroup

end Subgroup


namespace Group

section GrothendieckRigid

variable {G H : Type u} [Group G] [Group H]

variable (G) in
/-- A group $G$ is *Grothendieck rigid* if every injective homomorphism $f : H \to G$ from a group
$H$ in the same universe that induces a bijection on profinite completions is surjective. -/
def IsGrothendieckRigid : Prop :=
  ∀ ⦃H : Type u⦄ [Group H] (f : H →* G),
    Function.Injective f → IsProfiniteEquivalence f → Function.Surjective f

variable (G) in
/-- Definitional unfolding of `Group.IsGrothendieckRigid`. -/
lemma isGrothendieckRigid_def :
    IsGrothendieckRigid G =
      (∀ ⦃H : Type u⦄ [Group H] (f : H →* G),
        Function.Injective f → IsProfiniteEquivalence f → Function.Surjective f) := by
  rfl

/-- Logical characterization of `Group.IsGrothendieckRigid`. -/
@[grind =]
lemma isGrothendieckRigid_iff :
    IsGrothendieckRigid G ↔
      ∀ ⦃H : Type u⦄ [Group H] (f : H →* G),
        Function.Injective f → IsProfiniteEquivalence f → Function.Surjective f := by
  rfl

/-- A group $G$ is Grothendieck rigid if and only if no homomorphism $f : H \to G$ into $G$ is a
Grothendieck pair. -/
theorem isGrothendieckRigid_iff_forall_not_isGrothendieckPair :
    IsGrothendieckRigid G ↔ ∀ ⦃H : Type u⦄ [Group H] (f : H →* G), ¬ IsGrothendieckPair f := by
  rw [isGrothendieckRigid_iff]
  refine forall₂_congr fun K hK ↦ forall_congr' fun f ↦ ?_
  rw [isGrothendieckPair_iff]
  tauto

/-- A group $G$ is Grothendieck rigid if and only if $G$ has no Grothendieck subgroups. -/
theorem isGrothendieckRigid_iff_forall_not_isGrothendieckSubgroup :
    IsGrothendieckRigid G ↔ ∀ K : Subgroup G, ¬ K.IsGrothendieckSubgroup := by
  rw [isGrothendieckRigid_iff_forall_not_isGrothendieckPair]
  constructor
  · intro h K
    exact h K.subtype
  · intro h L hL f hf
    exact h f.range ((f.isGrothendieckSubgroup_range_iff_of_injective hf.injective).mpr hf)

/-- Grothendieck rigidity is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isGrothendieckRigid_iff (e : G ≃* H) :
    IsGrothendieckRigid G ↔ IsGrothendieckRigid H := by
  simp only [isGrothendieckRigid_iff_forall_not_isGrothendieckPair]
  constructor
  · intro hG K hK f hf
    refine hG (e.symm.toMonoidHom.comp f)
      ⟨e.symm.injective.comp hf.injective,
        e.symm.isProfiniteEquivalence.comp hf.isProfiniteEquivalence,
        fun hsurj ↦ hf.not_surjective ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    exact ⟨x, e.symm.injective hx⟩
  · intro hH K hK f hf
    refine hH (e.toMonoidHom.comp f) ⟨e.injective.comp hf.injective,
      e.isProfiniteEquivalence.comp hf.isProfiniteEquivalence, fun hsurj ↦ hf.not_surjective ?_⟩
    intro x
    obtain ⟨z, hz⟩ := hsurj (e x)
    exact ⟨z, e.injective hz⟩

end GrothendieckRigid

section ResiduallyFiniteTransfer

/-- Every finitely generated commutative group is residually finite. -/
theorem _root_.CommGroup.residuallyFinite_of_fg (G : Type*) [CommGroup G] [Group.FG G] :
    ResiduallyFinite G := by
  obtain ⟨ι, j, hι, hj, p, hp, e, ⟨equiv⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, ResiduallyFinite (Multiplicative (ZMod (p i ^ e i))) := fun i ↦ by
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
    infer_instance
  exact ResiduallyFinite.of_injective (f := equiv.toMonoidHom) equiv.injective

end ResiduallyFiniteTransfer

section FiniteGroupRigidity

variable {G H : Type u} [Group G] [Group H]

/-- No homomorphism into a finite group is a Grothendieck pair. -/
theorem not_isGrothendieckPair_of_finite_right [Finite H] (f : G →* H) :
    ¬ IsGrothendieckPair f := fun h ↦
  h.not_surjective <|
    f.surjective_of_profiniteCompletionMap_surjective_of_finite h.isProfiniteEquivalence.surjective

variable (G) in
/-- Every finite group is Grothendieck rigid. -/
theorem isGrothendieckRigid_of_finite [Finite G] :
    IsGrothendieckRigid G :=
  isGrothendieckRigid_iff_forall_not_isGrothendieckPair.mpr
    fun {K} [Group K] f ↦ not_isGrothendieckPair_of_finite_right f

/-- No homomorphism from a finite group into a residually finite group is a Grothendieck pair. -/
theorem not_isGrothendieckPair_of_finite_left_of_residuallyFinite [Finite G] [ResiduallyFinite H]
    (f : G →* H) : ¬ IsGrothendieckPair f := by
  intro h
  have : Finite (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    Finite.of_surjective _ (TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite G).2
  have : Finite (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :=
    Finite.of_surjective _ h.isProfiniteEquivalence.surjective
  have heta : Function.Injective (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (GrpCat.of H)).mpr
      inferInstance
  have : Finite H := Finite.of_injective _ heta
  exact not_isGrothendieckPair_of_finite_right f h

end FiniteGroupRigidity

section FGAbelianRigidity

/-- A homomorphism $f : H \to G$ into a finitely generated commutative group $G$ whose induced map
$\widehat{f} : \widehat{H} \to \widehat{G}$ on profinite completions is surjective must itself be
surjective. -/
theorem _root_.MonoidHom.surjective_of_profiniteCompletionMap_surjective_of_fg {G H : Type u}
    [CommGroup G] [Group.FG G] [Group H] {f : H →* G}
    (hf : Function.Surjective f.profiniteCompletionMap) : Function.Surjective f := by
  by_contra hnot
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ f.range := by
    by_contra! hall
    exact hnot hall
  have : Group.FG (G ⧸ f.range) := QuotientGroup.fg f.range
  have : ResiduallyFinite (G ⧸ f.range) := CommGroup.residuallyFinite_of_fg (G ⧸ f.range)
  have hmk : (QuotientGroup.mk g : G ⧸ f.range) ≠ 1 := by
    rwa [ne_eq, QuotientGroup.eq_one_iff]
  obtain ⟨M, hM⟩ := exists_finiteIndexNormalSubgroup_notMem (QuotientGroup.mk g) hmk
  let N : FiniteIndexNormalSubgroup G := M.comap (QuotientGroup.mk' f.range)
  have hle : f.range ≤ N.toSubgroup := fun x hx ↦ by
    change QuotientGroup.mk' f.range x ∈ M
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem M
  have htop : f.range ⊔ N.toSubgroup = ⊤ := (f.profiniteCompletionMap_surjective_iff.mp hf) N
  rw [sup_of_le_right hle] at htop
  have hgN : g ∈ N.toSubgroup := by
    rw [htop]
    exact Subgroup.mem_top g
  exact hM hgN

/-- No homomorphism into a finitely generated commutative group is a Grothendieck pair. -/
theorem _root_.CommGroup.not_isGrothendieckPair_of_fg {G H : Type u} [Group G] [CommGroup H]
    [Group.FG H] (f : G →* H) : ¬ IsGrothendieckPair f :=
  fun h ↦ h.not_surjective
    (f.surjective_of_profiniteCompletionMap_surjective_of_fg h.isProfiniteEquivalence.surjective)

/-- Every finitely generated commutative group is Grothendieck rigid. -/
theorem _root_.CommGroup.isGrothendieckRigid_of_fg (G : Type u) [CommGroup G] [Group.FG G] :
    IsGrothendieckRigid G :=
  isGrothendieckRigid_iff_forall_not_isGrothendieckPair.mpr
    fun {H} [Group H] f ↦ CommGroup.not_isGrothendieckPair_of_fg f

end FGAbelianRigidity

section Witnesses

/-- The profinite completion of `Multiplicative ℤ` is nontrivial because `Multiplicative ℤ` is
nontrivial and residually finite. -/
scoped instance instNontrivialCompletionMultiplicativeInt :
    Nontrivial (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))) :=
  ((ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
    (GrpCat.of (Multiplicative ℤ))).mpr inferInstance).nontrivial

/-- The profinite completion of `Multiplicative ℤ` is infinite because `Multiplicative ℤ` is
infinite and embeds into its profinite completion. -/
scoped instance instInfiniteCompletionMultiplicativeInt :
    Infinite (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))) :=
  Infinite.of_injective _
    ((ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (GrpCat.of (Multiplicative ℤ))).mpr inferInstance)

/-- Non-vacuity witness for `Group.IsGrothendieckRigid` on an infinite `[Nontrivial]` group:
`Multiplicative ℤ` is Grothendieck rigid. -/
theorem isGrothendieckRigid_multiplicative_int : IsGrothendieckRigid (Multiplicative ℤ) :=
  CommGroup.isGrothendieckRigid_of_fg (Multiplicative ℤ)

/-- For any group $G$, the left factor inclusion $G \hookrightarrow G \times \mathbb{Q}$ (written
multiplicatively) is a profinite equivalence, since `Multiplicative ℚ` has no nontrivial finite
quotients. -/
theorem isProfiniteEquivalence_inl_multiplicative_rat (G : Type) [Group G] :
    IsProfiniteEquivalence (MonoidHom.inl G (Multiplicative ℚ)) := by
  let f := MonoidHom.inl G (Multiplicative ℚ)
  rw [isProfiniteEquivalence_iff]
  refine ⟨?_, ?_⟩
  · have hleft : Function.LeftInverse
        (MonoidHom.fst G (Multiplicative ℚ)).profiniteCompletionMap f.profiniteCompletionMap := by
      intro x
      rw [← MonoidHom.profiniteCompletionMap_comp_apply, MonoidHom.fst_comp_inl,
        MonoidHom.profiniteCompletionMap_id_apply]
    exact hleft.injective
  · rw [f.profiniteCompletionMap_surjective_iff]
    intro N
    rw [Subgroup.eq_top_iff']
    rintro ⟨a, b⟩
    have hinr_one :
        (QuotientGroup.mk' N.toSubgroup).comp (MonoidHom.inr G (Multiplicative ℚ)) = 1 :=
      MonoidHom.eq_one_of_multiplicative_rat _
    have hb_mk : (QuotientGroup.mk (1, b) : (G × Multiplicative ℚ) ⧸ N.toSubgroup) = 1 :=
      DFunLike.congr_fun hinr_one b
    have hb_mem : ((1 : G), b) ∈ N.toSubgroup := (QuotientGroup.eq_one_iff (1, b)).mp hb_mk
    have ha_mem : (a, (1 : Multiplicative ℚ)) ∈ f.range := ⟨a, rfl⟩
    have hprod : (a, (1 : Multiplicative ℚ)) * (1, b) ∈ f.range ⊔ N.toSubgroup :=
      Subgroup.mul_mem_sup ha_mem hb_mem
    simpa using hprod

/-- For any group $G$, the left factor inclusion $G \hookrightarrow G \times \mathbb{Q}$ (written
multiplicatively) is a Grothendieck pair. -/
theorem isGrothendieckPair_inl_multiplicative_rat (G : Type) [Group G] :
    IsGrothendieckPair (MonoidHom.inl G (Multiplicative ℚ)) := by
  refine ⟨fun a₁ a₂ h ↦ (Prod.mk.inj h).1, isProfiniteEquivalence_inl_multiplicative_rat G, ?_⟩
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (1, Multiplicative.ofAdd 1)
  have h01 : (0 : ℚ) = 1 := Multiplicative.ofAdd.injective (Prod.mk.inj ha).2
  exact zero_ne_one h01

/-- Non-vacuity witness for `Group.IsGrothendieckPair` on infinite `[Nontrivial]` groups: the left
factor inclusion `Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℚ` is a Grothendieck
pair. -/
theorem isGrothendieckPair_inl_multiplicative_int_rat :
    IsGrothendieckPair (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℚ)) :=
  isGrothendieckPair_inl_multiplicative_rat (Multiplicative ℤ)

/-- Non-vacuity witness for `Subgroup.IsGrothendieckSubgroup` on an infinite `[Nontrivial]` group:
the first factor `Multiplicative ℤ × {1}` is a Grothendieck subgroup of
`Multiplicative ℤ × Multiplicative ℚ`. -/
theorem isGrothendieckSubgroup_range_inl_multiplicative_int_rat :
    (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℚ)).range.IsGrothendieckSubgroup := by
  refine
    (MonoidHom.isGrothendieckSubgroup_range_iff_of_injective
      (f := MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℚ)) ?_).mpr
      isGrothendieckPair_inl_multiplicative_int_rat
  exact fun _ _ h ↦ (Prod.mk.inj h).1

/-- Non-tautology witness for `Group.IsGrothendieckRigid`: the infinite `[Nontrivial]` group
`Multiplicative ℤ × Multiplicative ℚ` is not Grothendieck rigid. -/
theorem not_isGrothendieckRigid_multiplicative_int_prod_rat :
    ¬ IsGrothendieckRigid (Multiplicative ℤ × Multiplicative ℚ) :=
  fun h ↦ isGrothendieckRigid_iff_forall_not_isGrothendieckPair.mp h
    (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℚ))
    isGrothendieckPair_inl_multiplicative_int_rat

/-- Sharpness witness for `Group.not_isGrothendieckPair_of_finite_left_of_residuallyFinite`: when
residual finiteness of the codomain is dropped, even the finite `[Nontrivial]` group
`Multiplicative (ZMod 2)` admits a Grothendieck pair into
`Multiplicative (ZMod 2) × Multiplicative ℚ`. -/
theorem isGrothendieckPair_inl_multiplicative_zmod_two_rat :
    IsGrothendieckPair (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative ℚ)) :=
  isGrothendieckPair_inl_multiplicative_rat (Multiplicative (ZMod 2))

end Witnesses

end Group
