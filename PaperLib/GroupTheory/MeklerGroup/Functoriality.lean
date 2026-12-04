module

public import PaperLib.GroupTheory.MeklerGroup.Defs
public import Mathlib.Algebra.Order.Group.End

/-!
# Functoriality of Mekler Groups under Graph Isomorphisms and Automorphisms

This module constructs the canonical functorial action of graph isomorphisms
$\phi : \Gamma \simeq_g \Gamma'$ and graph automorphisms $\phi \in \mathrm{Aut}(\Gamma)$ on
Mekler's Baer–Lazard group $H_p(\Gamma)$. Twisting central non-edge coordinates by the orientation
sign $\varepsilon_\phi(u, v) \in \{\pm 1\} \subseteq \mathbb{Z}/p\mathbb{Z}$ intertwines
$\omega_\Gamma$ with $\omega_{\Gamma'}$ and makes $\Gamma \mapsto H_p(\Gamma)$ functorial on simple
graphs and their isomorphisms.

## Main declarations

- `SimpleGraph.MeklerGroup.isoSign`: Orientation sign
  $\varepsilon_\pi(u, v) \in \mathbb{Z}/p\mathbb{Z}$ comparing `WellOrderingRel` along a vertex
  bijection $\pi : V \simeq V'$.
- `SimpleGraph.MeklerGroup.isoMapNonEdgePair`: Bijection
  $\mathrm{NonEdgePair}(\Gamma) \simeq \mathrm{NonEdgePair}(\Gamma')$ induced by
  $\phi : \Gamma \simeq_g \Gamma'$.
- `SimpleGraph.MeklerGroup.mapCentral`: Signed pushforward $\phi_\sharp$ on central coordinates
  intertwining $\omega_\Gamma$ with $\omega_{\Gamma'}$.
- `SimpleGraph.MeklerGroup.mapIso`: Canonical group isomorphism
  $\hat{\phi} : H_p(\Gamma) \simeq^* H_p(\Gamma')$ induced by $\phi : \Gamma \simeq_g \Gamma'$.
- `SimpleGraph.MeklerGroup.mapAut`: Canonical group homomorphism
  $\mathrm{Aut}(\Gamma) \to \mathrm{Aut}(H_p(\Gamma))$.
- `SimpleGraph.MeklerGroup.support_mapIso`, `SimpleGraph.MeklerGroup.supportLength_mapIso`,
  `SimpleGraph.MeklerGroup.isVertexLike_mapIso_iff`: Equivariance of vertex support and invariance
  of support length and vertex-like elements under `mapIso`.
-/

@[expose] public section

namespace SimpleGraph.MeklerGroup

section Functoriality

variable {V V' : Type*} {p : ℕ} {Γ : SimpleGraph V} {Γ' : SimpleGraph V'}

variable (p) in
/-- Orientation sign $\varepsilon_\pi(u, v) \in \mathbb{Z}/p\mathbb{Z}$ comparing `WellOrderingRel`
on $V$ and $V'$ under a bijection $\pi : V \simeq V'$, equal to $0$ on the diagonal $u = v$, $+1$
when $u \ne v$ and $(u \prec v \leftrightarrow \pi(u) \prec \pi(v))$, and $-1$ otherwise. -/
noncomputable def isoSign (π : V ≃ V') (u v : V) : ZMod p :=
  @ite _ (u = v) (Classical.propDecidable _) 0
    (@ite _ (WellOrderingRel u v ↔ WellOrderingRel (π u) (π v))
      (@instDecidableIff _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 (-1))

variable (p) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.isoSign`. -/
lemma isoSign_def (π : V ≃ V') (u v : V) :
    isoSign p π u v =
      @ite _ (u = v) (Classical.propDecidable _) 0
        (@ite _ (WellOrderingRel u v ↔ WellOrderingRel (π u) (π v))
          (@instDecidableIff _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 (-1)) :=
  rfl

variable (p) in
/-- `SimpleGraph.MeklerGroup.isoSign` vanishes on diagonal pairs $(u, u)$. -/
@[simp]
lemma isoSign_same (π : V ≃ V') (u : V) : isoSign p π u u = 0 := by classical simp [isoSign_def]

variable (p) in
/-- For distinct vertices $u \ne v$, `SimpleGraph.MeklerGroup.isoSign` along `Equiv.refl` is $1$. -/
@[simp]
lemma isoSign_refl_of_ne {u v : V} (hne : u ≠ v) : isoSign p (Equiv.refl V) u v = 1 := by
  classical simp [isoSign_def, hne]

variable (p) in
/-- `SimpleGraph.MeklerGroup.isoSign` is symmetric in its two vertex arguments. -/
lemma isoSign_swap (π : V ≃ V') (u v : V) : isoSign p π u v = isoSign p π v u := by
  classical
  by_cases hne : u = v
  · subst hne; rfl
  · have hne' : v ≠ u := Ne.symm hne
    have hswap1 : WellOrderingRel v u ↔ ¬ WellOrderingRel u v :=
      ⟨fun hba hab' ↦ asymm hab' hba, fun hnot ↦
        (trichotomous_of WellOrderingRel u v).resolve_left hnot |>.resolve_left hne⟩
    have hswap2 : WellOrderingRel (π v) (π u) ↔ ¬ WellOrderingRel (π u) (π v) :=
      ⟨fun hba hab' ↦ asymm hab' hba, fun hnot ↦
        (trichotomous_of WellOrderingRel (π u) (π v)).resolve_left hnot
          |>.resolve_left (π.injective.ne hne)⟩
    simp only [isoSign_def, hne, hne', ↓reduceIte, hswap1, hswap2, not_iff_not]

variable (p) in
/-- Evaluating `SimpleGraph.MeklerGroup.isoSign` of $\pi^{-1}$ at $(\pi(u), \pi(v))$ agrees with
`SimpleGraph.MeklerGroup.isoSign` of $\pi$ at $(u, v)$. -/
lemma isoSign_symm_apply (π : V ≃ V') (u v : V) :
    isoSign p π.symm (π u) (π v) = isoSign p π u v := by
  classical
  by_cases hne : u = v
  · subst hne; simp
  · simp only [isoSign_def, hne, π.injective.ne hne, ↓reduceIte, Equiv.symm_apply_apply]
    exact if_congr iff_comm rfl rfl

variable (p) in
/-- Cocycle law for `SimpleGraph.MeklerGroup.isoSign` under composition on distinct vertices:
$\varepsilon_{\sigma \circ \pi}(u, v) = \varepsilon_\sigma(\pi(u), \pi(v)) \cdot
\varepsilon_\pi(u, v)$. -/
lemma isoSign_trans {V'' : Type*} (π : V ≃ V') (σ : V' ≃ V'') {u v : V} (hne : u ≠ v) :
    isoSign p (π.trans σ) u v = isoSign p σ (π u) (π v) * isoSign p π u v := by
  classical
  have hπ : π u ≠ π v := π.injective.ne hne
  simp only [isoSign_def, hne, hπ, ↓reduceIte, Equiv.trans_apply]
  by_cases h1 : WellOrderingRel u v <;>
    by_cases h2 : WellOrderingRel (π u) (π v) <;>
    by_cases h3 : WellOrderingRel (σ (π u)) (σ (π v)) <;>
    simp [h1, h2, h3]

/-- Pushing finitely supported functions $x, y : V \to_0 \mathbb{Z}/p\mathbb{Z}$ forward along a
bijection $\pi : V \simeq V'$ multiplies `SimpleGraph.orientedCross` at distinct vertices $u \ne v$
by the orientation sign `SimpleGraph.MeklerGroup.isoSign` of $\pi^{-1}$. -/
lemma orientedCross_equivMapDomain (π : V ≃ V') (x y : V →₀ ZMod p) {u v : V} (hne : u ≠ v) :
    orientedCross (Finsupp.equivMapDomain π x) (Finsupp.equivMapDomain π y) (π u) (π v) =
      isoSign p π.symm (π u) (π v) * orientedCross x y u v := by
  classical
  have hswap1 : WellOrderingRel v u ↔ ¬ WellOrderingRel u v :=
    ⟨fun hba hab' ↦ asymm hab' hba, fun hnot ↦
      (trichotomous_of WellOrderingRel u v).resolve_left hnot |>.resolve_left hne⟩
  have hswap2 : WellOrderingRel (π v) (π u) ↔ ¬ WellOrderingRel (π u) (π v) :=
    ⟨fun hba hab' ↦ asymm hab' hba, fun hnot ↦
      (trichotomous_of WellOrderingRel (π u) (π v)).resolve_left hnot
        |>.resolve_left (π.injective.ne hne)⟩
  simp only [orientedCross_def, isoSign_def, π.injective.ne hne, ↓reduceIte,
    Equiv.symm_apply_apply, Finsupp.equivMapDomain_apply, hswap1, hswap2]
  by_cases h1 : WellOrderingRel u v <;> by_cases h2 : WellOrderingRel (π u) (π v) <;> simp [h1, h2]

private lemma map_nonEdgePair_proof (φ : Γ ≃g Γ') (e : NonEdgePair Γ) :
    ¬ (Sym2.map φ e.1).IsDiag ∧ Sym2.map φ e.1 ∉ Γ'.edgeSet := by
  rcases e with ⟨e, hdiag, hnedge⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hdiag hnedge ⊢
  exact ⟨φ.injective.ne hdiag, φ.map_adj_iff.not.mpr hnedge⟩

/-- The bijection $\mathrm{NonEdgePair}(\Gamma) \simeq \mathrm{NonEdgePair}(\Gamma')$ induced by a
graph isomorphism $\phi : \Gamma \simeq_g \Gamma'$. -/
def isoMapNonEdgePair (φ : Γ ≃g Γ') : NonEdgePair Γ ≃ NonEdgePair Γ' where
  toFun e := ⟨Sym2.map φ e.1, by exact map_nonEdgePair_proof φ e⟩
  invFun e' := ⟨Sym2.map φ.symm e'.1, by exact map_nonEdgePair_proof φ.symm e'⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e' := Subtype.ext (by simp [Sym2.map_map])

/-- Definitional characterization of `SimpleGraph.MeklerGroup.isoMapNonEdgePair` on pairs. -/
lemma isoMapNonEdgePair_def (φ : Γ ≃g Γ') (e : NonEdgePair Γ) :
    isoMapNonEdgePair φ e = ⟨Sym2.map φ e.1, (isoMapNonEdgePair φ e).2⟩ := rfl

/-- Underlying unordered pair of `SimpleGraph.MeklerGroup.isoMapNonEdgePair` applied to $e$. -/
@[simp]
lemma isoMapNonEdgePair_coe (φ : Γ ≃g Γ') (e : NonEdgePair Γ) :
    (isoMapNonEdgePair φ e : Sym2 V') = Sym2.map φ e.1 := rfl

/-- The inverse of `isoMapNonEdgePair` is `isoMapNonEdgePair` of the inverse isomorphism. -/
@[simp]
lemma isoMapNonEdgePair_symm (φ : Γ ≃g Γ') :
    (isoMapNonEdgePair φ).symm = isoMapNonEdgePair φ.symm := rfl

/-- The identity graph isomorphism induces `Equiv.refl` on `SimpleGraph.NonEdgePair`. -/
@[simp]
lemma isoMapNonEdgePair_refl :
    isoMapNonEdgePair (SimpleGraph.Iso.refl : Γ ≃g Γ) = Equiv.refl (NonEdgePair Γ) := by
  ext e : 2; simp

/-- `SimpleGraph.MeklerGroup.isoMapNonEdgePair` respects composition of graph isomorphisms. -/
lemma isoMapNonEdgePair_trans {V'' : Type*} {Γ'' : SimpleGraph V''}
    (φ : Γ ≃g Γ') (ψ : Γ' ≃g Γ'') :
    isoMapNonEdgePair (φ.trans ψ) = (isoMapNonEdgePair φ).trans (isoMapNonEdgePair ψ) := by
  ext e : 2; simp [Sym2.map_map]

/-- Signed pushforward $\phi_\sharp : (\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z})
\to (\mathrm{NonEdgePair}(\Gamma') \to_0 \mathbb{Z}/p\mathbb{Z})$ of central coordinates along a
graph isomorphism $\phi : \Gamma \simeq_g \Gamma'$, twisted by `SimpleGraph.MeklerGroup.isoSign`. -/
noncomputable def mapCentral (φ : Γ ≃g Γ') (z : NonEdgePair Γ →₀ ZMod p) :
    NonEdgePair Γ' →₀ ZMod p :=
  Finsupp.onFinset (Finsupp.equivMapDomain (isoMapNonEdgePair φ) z).support
    (fun e' ↦ Sym2.lift ⟨isoSign p φ.symm.toEquiv, isoSign_swap p φ.symm.toEquiv⟩ e'.1 *
      Finsupp.equivMapDomain (isoMapNonEdgePair φ) z e')
    (fun _ he' ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul he'))

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.mapCentral`. -/
lemma mapCentral_def (φ : Γ ≃g Γ') (z : NonEdgePair Γ →₀ ZMod p) :
    mapCentral φ z =
      Finsupp.onFinset (Finsupp.equivMapDomain (isoMapNonEdgePair φ) z).support
        (fun e' ↦ Sym2.lift ⟨isoSign p φ.symm.toEquiv, isoSign_swap p φ.symm.toEquiv⟩ e'.1 *
          Finsupp.equivMapDomain (isoMapNonEdgePair φ) z e')
        (fun _ he' ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul he')) := rfl

/-- Pointwise evaluation of `SimpleGraph.MeklerGroup.mapCentral` at a non-edge pair $e'$. -/
@[simp]
lemma mapCentral_apply (φ : Γ ≃g Γ') (z : NonEdgePair Γ →₀ ZMod p) (e' : NonEdgePair Γ') :
    mapCentral φ z e' =
      Sym2.lift ⟨isoSign p φ.symm.toEquiv, isoSign_swap p φ.symm.toEquiv⟩ e'.1 *
        z ((isoMapNonEdgePair φ).symm e') := rfl

/-- `SimpleGraph.MeklerGroup.mapCentral` preserves addition. -/
@[simp]
lemma mapCentral_add (φ : Γ ≃g Γ') (z₁ z₂ : NonEdgePair Γ →₀ ZMod p) :
    mapCentral φ (z₁ + z₂) = mapCentral φ z₁ + mapCentral φ z₂ := by
  ext e'; simp only [mapCentral_apply, Finsupp.add_apply]; ring

/-- `SimpleGraph.MeklerGroup.mapCentral` preserves $(\mathbb{Z}/p\mathbb{Z})$-scalar
multiplication. -/
@[simp]
lemma mapCentral_smul (φ : Γ ≃g Γ') (c : ZMod p) (z : NonEdgePair Γ →₀ ZMod p) :
    mapCentral φ (c • z) = c • mapCentral φ z := by
  ext e'; simp only [mapCentral_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- `SimpleGraph.MeklerGroup.mapCentral` sends zero to zero. -/
@[simp]
lemma mapCentral_zero (φ : Γ ≃g Γ') : mapCentral φ (0 : NonEdgePair Γ →₀ ZMod p) = 0 := by
  ext; simp

/-- `SimpleGraph.MeklerGroup.mapCentral` sends a basis vector supported on $\{u, v\}$ to the
$\varepsilon_\phi(u, v)$-signed basis vector supported on $\{\phi(u), \phi(v)\}$. -/
@[simp]
lemma mapCentral_single (φ : Γ ≃g Γ') {u v : V}
    (h : ¬ (s(u, v) : Sym2 V).IsDiag ∧ s(u, v) ∉ Γ.edgeSet) (c : ZMod p) :
    mapCentral φ (Finsupp.single ⟨s(u, v), h⟩ c) =
      Finsupp.single (isoMapNonEdgePair φ ⟨s(u, v), h⟩) (isoSign p φ.toEquiv u v * c) := by
  classical
  ext e'
  by_cases he' : e' = isoMapNonEdgePair φ ⟨s(u, v), h⟩
  · subst he'
    rw [mapCentral_apply, Equiv.symm_apply_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact congrArg (· * c) (isoSign_symm_apply p φ.toEquiv u v)
  · have hsymm : (isoMapNonEdgePair φ).symm e' ≠ ⟨s(u, v), h⟩ :=
      fun heq ↦ he' ((isoMapNonEdgePair φ).eq_symm_apply.mp heq.symm).symm
    rw [mapCentral_apply, Finsupp.single_eq_of_ne hsymm, mul_zero, Finsupp.single_eq_of_ne he']

/-- Pushing central coordinates along the identity graph isomorphism is the identity. -/
@[simp]
lemma mapCentral_refl (z : NonEdgePair Γ →₀ ZMod p) :
    mapCentral (SimpleGraph.Iso.refl : Γ ≃g Γ) z = z := by
  ext ⟨e, hdiag, hnedge⟩
  induction e using Sym2.ind with | _ u v =>
  have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
  have hpair : (isoMapNonEdgePair (SimpleGraph.Iso.refl : Γ ≃g Γ)).symm ⟨s(u, v), hdiag, hnedge⟩ =
      ⟨s(u, v), hdiag, hnedge⟩ := rfl
  change isoSign p (Equiv.refl V) u v *
    z ((isoMapNonEdgePair (SimpleGraph.Iso.refl : Γ ≃g Γ)).symm ⟨s(u, v), hdiag, hnedge⟩) =
    z ⟨s(u, v), hdiag, hnedge⟩
  rw [hpair, isoSign_refl_of_ne p hne, one_mul]

/-- `SimpleGraph.MeklerGroup.mapCentral` respects composition of graph isomorphisms. -/
lemma mapCentral_trans {V'' : Type*} {Γ'' : SimpleGraph V''}
    (φ : Γ ≃g Γ') (ψ : Γ' ≃g Γ'') (z : NonEdgePair Γ →₀ ZMod p) :
    mapCentral (φ.trans ψ) z = mapCentral ψ (mapCentral φ z) := by
  ext ⟨e'', hdiag'', hnedge''⟩
  induction e'' using Sym2.ind with | _ u'' v'' =>
  simp only [Sym2.mk_isDiag_iff] at hdiag''
  have hsign := isoSign_trans p ψ.symm.toEquiv φ.symm.toEquiv hdiag''
  have hsymm : (isoMapNonEdgePair (φ.trans ψ)).symm ⟨s(u'', v''), hdiag'', hnedge''⟩ =
      (isoMapNonEdgePair φ).symm ((isoMapNonEdgePair ψ).symm ⟨s(u'', v''), hdiag'', hnedge''⟩) := by
    rw [isoMapNonEdgePair_trans]; rfl
  simp only [mapCentral_apply, hsymm]
  have hlhs : Sym2.lift ⟨isoSign p (φ.trans ψ).symm.toEquiv,
      isoSign_swap p (φ.trans ψ).symm.toEquiv⟩ s(u'', v'') =
      isoSign p (ψ.symm.toEquiv.trans φ.symm.toEquiv) u'' v'' := rfl
  have hrhs1 : Sym2.lift ⟨isoSign p ψ.symm.toEquiv, isoSign_swap p ψ.symm.toEquiv⟩ s(u'', v'') =
      isoSign p ψ.symm.toEquiv u'' v'' := rfl
  have hrhs2 : Sym2.lift ⟨isoSign p φ.symm.toEquiv, isoSign_swap p φ.symm.toEquiv⟩
      ((isoMapNonEdgePair ψ).symm ⟨s(u'', v''), hdiag'', hnedge''⟩).1 =
      isoSign p φ.symm.toEquiv (ψ.symm.toEquiv u'') (ψ.symm.toEquiv v'') := rfl
  rw [hlhs, hsign, hrhs1, hrhs2]; ring

/-- Pushing forward central coordinates along $\phi$ and then $\phi^{-1}$ is the identity. -/
lemma mapCentral_symm_mapCentral (φ : Γ ≃g Γ') (z : NonEdgePair Γ →₀ ZMod p) :
    mapCentral φ.symm (mapCentral φ z) = z := by
  rw [← mapCentral_trans, RelIso.self_trans_symm, mapCentral_refl]

/-- `SimpleGraph.MeklerGroup.mapCentral` intertwines $\omega_\Gamma$ with $\omega_{\Gamma'}$. -/
lemma mapCentral_nonEdgeCocycle (φ : Γ ≃g Γ') (x y : V →₀ ZMod p) :
    mapCentral φ (nonEdgeCocycle Γ x y) =
      nonEdgeCocycle Γ' (Finsupp.equivMapDomain φ.toEquiv x)
        (Finsupp.equivMapDomain φ.toEquiv y) := by
  ext ⟨e', hdiag', hnedge'⟩
  induction e' using Sym2.ind with | _ u' v' =>
  simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hdiag' hnedge'
  have hne : φ.symm u' ≠ φ.symm v' := φ.symm.injective.ne hdiag'
  have hcross := orientedCross_equivMapDomain (p := p) φ.toEquiv x y hne
  simp only [RelIso.coe_fn_toEquiv, RelIso.apply_symm_apply] at hcross
  simp only [mapCentral_apply, nonEdgeCocycle_apply, Sym2.lift_mk, hcross]; rfl

variable (p) in
/-- Canonical group isomorphism $\hat{\phi} : H_p(\Gamma) \simeq^* H_p(\Gamma')$ induced by a
graph isomorphism $\phi : \Gamma \simeq_g \Gamma'$. -/
noncomputable def mapIso (φ : Γ ≃g Γ') : MeklerGroup p Γ ≃* MeklerGroup p Γ' where
  toFun g := ⟨Finsupp.equivMapDomain φ.toEquiv g.ab, mapCentral φ g.central⟩
  invFun g' := ⟨Finsupp.equivMapDomain φ.symm.toEquiv g'.ab, mapCentral φ.symm g'.central⟩
  left_inv g := MeklerGroup.ext
    (by ext u; simp only [Finsupp.equivMapDomain_apply]; exact congrArg g.ab (φ.symm_apply_apply u))
    (mapCentral_symm_mapCentral φ g.central)
  right_inv g' := MeklerGroup.ext
    (by ext u'; simp only [Finsupp.equivMapDomain_apply]
        exact congrArg g'.ab (φ.apply_symm_apply u'))
    (mapCentral_symm_mapCentral φ.symm g'.central)
  map_mul' g h := MeklerGroup.ext
    (by ext u'; simp [Finsupp.equivMapDomain_apply])
    (by simp only [mul_central, mapCentral_add, mapCentral_smul, mapCentral_nonEdgeCocycle])

variable (p) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.mapIso` applied to $g$. -/
lemma mapIso_def (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    mapIso p φ g = ⟨Finsupp.equivMapDomain φ.toEquiv g.ab, mapCentral φ g.central⟩ := rfl

/-- The abelianization coordinate of $\hat{\phi}(g)$ pushes $g.\mathrm{ab}$ forward along $\phi$. -/
@[simp]
lemma mapIso_ab (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    (mapIso p φ g).ab = Finsupp.equivMapDomain φ.toEquiv g.ab := rfl

/-- The central coordinate of $\hat{\phi}(g)$ is `mapCentral` applied to $g.\mathrm{central}$. -/
@[simp]
lemma mapIso_central (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    (mapIso p φ g).central = mapCentral φ g.central := rfl

/-- Evaluating the abelianization coordinate of $\hat{\phi}(g)$ at $\phi(v)$ recovers
$g.\mathrm{ab}(v)$. -/
lemma mapIso_ab_apply (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) (v : V) :
    (mapIso p φ g).ab (φ v) = g.ab v := by
  simp only [mapIso_ab, Finsupp.equivMapDomain_apply]
  exact congrArg g.ab (φ.toEquiv.symm_apply_apply v)

/-- The identity graph isomorphism induces the identity group isomorphism on $H_p(\Gamma)$. -/
@[simp]
lemma mapIso_refl :
    mapIso p (SimpleGraph.Iso.refl : Γ ≃g Γ) = MulEquiv.refl (MeklerGroup p Γ) := by
  ext g : 1; exact MeklerGroup.ext (by ext u; rfl) (mapCentral_refl g.central)

/-- Lifting graph isomorphisms to `SimpleGraph.MeklerGroup` respects composition. -/
lemma mapIso_trans {V'' : Type*} {Γ'' : SimpleGraph V''} (φ : Γ ≃g Γ') (ψ : Γ' ≃g Γ'') :
    mapIso p (φ.trans ψ) = (mapIso p φ).trans (mapIso p ψ) := by
  ext g : 1; exact MeklerGroup.ext (by ext u''; rfl) (mapCentral_trans φ ψ g.central)

/-- The inverse of $\hat{\phi}$ is the group isomorphism induced by $\phi^{-1}$. -/
@[simp]
lemma mapIso_symm (φ : Γ ≃g Γ') : (mapIso p φ).symm = mapIso p φ.symm := rfl

/-- The induced group isomorphism $\hat{\phi} : H_p(\Gamma) \simeq^* H_p(\Gamma')$ sends each
vertex generator $x_v$ to $x_{\phi(v)}$. -/
@[simp]
theorem mapIso_gen (φ : Γ ≃g Γ') (v : V) : mapIso p φ (gen p Γ v) = gen p Γ' (φ v) := by
  refine MeklerGroup.ext ?_ (by simp [mapIso_central, gen_central])
  ext u'; classical
  simp only [mapIso_ab, gen_ab, Finsupp.equivMapDomain_single, RelIso.coe_fn_toEquiv]

/-- `abelianizationHom` intertwines `mapIso` with finitely supported pushforward along $\phi$. -/
@[simp]
lemma abelianizationHom_mapIso (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    abelianizationHom p Γ' (mapIso p φ g) =
      Multiplicative.ofAdd (Finsupp.equivMapDomain φ.toEquiv g.ab) := by
  rw [abelianizationHom_def, mapIso_ab]

/-- Additive image of `abelianizationHom` on `mapIso p φ g` pushes $g.\mathrm{ab}$ along $\phi$. -/
lemma toAdd_abelianizationHom_mapIso (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    Multiplicative.toAdd (abelianizationHom p Γ' (mapIso p φ g)) =
      Finsupp.equivMapDomain φ.toEquiv g.ab := by
  rw [toAdd_abelianizationHom, mapIso_ab]

variable (p Γ) in
/-- Canonical group homomorphism $\mathrm{Aut}(\Gamma) \to \mathrm{Aut}(H_p(\Gamma))$ lifting each
graph automorphism $\phi : \Gamma \simeq_g \Gamma$ via `SimpleGraph.MeklerGroup.mapIso` to a group
automorphism of $H_p(\Gamma)$. -/
noncomputable def mapAut : (Γ ≃g Γ) →* MulAut (MeklerGroup p Γ) where
  toFun φ := mapIso p φ
  map_one' := mapIso_refl
  map_mul' φ ψ := mapIso_trans ψ φ

variable (p Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.mapAut`. -/
lemma mapAut_def :
    mapAut p Γ =
      { toFun := fun φ ↦ mapIso p φ, map_one' := mapIso_refl,
        map_mul' := fun φ ψ ↦ mapIso_trans ψ φ } := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.mapAut` on $\phi : \Gamma \simeq_g \Gamma$ yields
`SimpleGraph.MeklerGroup.mapIso` applied to $\phi$. -/
@[simp]
lemma mapAut_apply (φ : Γ ≃g Γ) : mapAut p Γ φ = mapIso p φ := rfl

/-- Under `SimpleGraph.MeklerGroup.mapIso`, the support of $\hat{\phi}(g)$ is the image of
$\mathrm{supp}(g)$ under $\phi$. -/
@[simp]
lemma support_mapIso (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    (mapIso p φ g).support = g.support.map φ.toEquiv.toEmbedding := by
  ext u'
  simp only [mem_support_iff, mapIso_ab, Finsupp.equivMapDomain_apply, Finset.mem_map,
    Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨φ.symm u', h, φ.apply_symm_apply u'⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  rw [φ.toEquiv.symm_apply_apply]; exact hu

/-- `SimpleGraph.MeklerGroup.supportLength` is invariant under `SimpleGraph.MeklerGroup.mapIso`. -/
@[simp]
lemma supportLength_mapIso (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    (mapIso p φ g).supportLength = g.supportLength := by
  rw [supportLength_def, supportLength_def, support_mapIso, Finset.card_map]

/-- `SimpleGraph.MeklerGroup.IsVertexLike` is preserved along `SimpleGraph.MeklerGroup.mapIso`. -/
lemma mapIso_isVertexLike (φ : Γ ≃g Γ') {g : MeklerGroup p Γ} (hg : g.IsVertexLike) :
    (mapIso p φ g).IsVertexLike := by
  rcases isVertexLike_iff.mp hg with ⟨v, m, z, hm, hz, rfl⟩
  refine isVertexLike_iff.mpr ⟨φ v, m, mapIso p φ z, hm, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff] at hz ⊢
    intro h'
    have hcomm := congrArg (mapIso p φ) (hz (mapIso p φ.symm h'))
    simpa only [map_mul, ← mapIso_symm, MulEquiv.apply_symm_apply] using hcomm
  · simp only [map_mul, map_pow, mapIso_gen]

/-- The induced group isomorphism `SimpleGraph.MeklerGroup.mapIso` preserves and reflects
vertex-like elements. -/
theorem isVertexLike_mapIso_iff (φ : Γ ≃g Γ') (g : MeklerGroup p Γ) :
    (mapIso p φ g).IsVertexLike ↔ g.IsVertexLike :=
  ⟨fun h ↦ by
    have h' := mapIso_isVertexLike φ.symm h
    rwa [← mapIso_symm, MulEquiv.symm_apply_apply] at h',
   mapIso_isVertexLike φ⟩

end Functoriality

end SimpleGraph.MeklerGroup
