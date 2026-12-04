/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupExtension.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius

/-!
# Genuine Representations of Central Extensions and Twisted Jacquet Coinvariants

Nonlinear Brylinski–Deligne and Matsumoto metaplectic covers
$1 \to A \xrightarrow{\iota} E \xrightarrow{p} G \to 1$ replace linear algebraic groups by central
group extensions, requiring representations of $E$ and its Levi subgroups to transform under
$\iota(A)$ by a fixed central character $\vartheta : A \to k^\times$.

Building directly on `PaperLib.GroupTheory.GroupExtension.Basic`,
`PaperLib.RepresentationTheory.Reductive.Jacquet.Basic`, and
`PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius`, this module establishes:

* **Central group extensions**
  (`PaperLib.GroupExtension.isCentral_iff_forall_inl_mul_comm`,
  `PaperLib.GroupExtension.IsCentral.mul_inl_comm`,
  `PaperLib.GroupExtension.IsCentral.conj_inl_eq`,
  `PaperLib.GroupExtension.IsCentral.relabelKer`,
  `PaperLib.GroupExtension.IsCentral.relabelQuotient`): elementwise commutation characterization of
  `GroupExtension.IsCentral`, conjugation invariance on $\iota(A)$, and stability under kernel and
  quotient relabeling.
* **$\vartheta$-genuine and $(\pi, \vartheta)$-genuine representations**
  (`PaperLib.Representation.IsGenuineAlong`, `PaperLib.Representation.IsGenuineLevi`,
  `PaperLib.Representation.IsGenuineAlong.isGenuineLevi_jacquet`,
  `PaperLib.Representation.IsGenuineLevi.isGenuineAlong_smoothParabolicInd`,
  `PaperLib.Representation.IsGenuineAlong.smoothParabolicFrobeniusEquiv_apply_mk_inl`): permanence
  of $\vartheta$-genuineness under $\delta$-normalized Jacquet restriction, $\delta$-normalized
  smooth parabolic induction, and normalized Frobenius reciprocity, invariance under representation
  and extension equivalences, and compatibility with `GroupExtension.characterTwist`, with checked
  positive and negative `example` witnesses.
* **$\psi$-twisted Jacquet coinvariants and incompatible filtration vanishing**
  (`PaperLib.Representation.twistedJacquetSubmodule`,
  `PaperLib.Representation.twistedJacquetCoinvariants`, `PaperLib.Representation.twistedJacquetMk`,
  `PaperLib.Representation.twistedJacquetLift`,
  `PaperLib.Representation.twistedJacquetEquivariantSubmodule`,
  `PaperLib.Representation.twistedJacquetLiftEquiv`,
  `PaperLib.Representation.twistedJacquetSubmodule_eq_top_of_incompatible_filtration`,
  `PaperLib.Representation.subsingleton_twistedJacquetCoinvariants_of_incompatible_filtration`):
  universal property of $\psi$-twisted Jacquet coinvariants, untwisted specialization to
  `Representation.Coinvariants.ker` and `Representation.jacquetSubmodule`, and vanishing of
  $J_{U, \psi}(V)$ (`V(U, ψ) = ⊤`) when $V$ carries a finite filtration whose graded steps act by
  scalars $c_i$ with $c_i - \psi(u_i)$ a unit, with a checked nontrivial `example`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Representation.IsGenuineAlong`, `PaperLib.Representation.IsGenuineLevi`:
  $\vartheta$-genuineness along a group extension and $(\pi, \vartheta)$-genuineness on a Levi
  quotient.
* `PaperLib.Representation.twistedJacquetSubmodule`,
  `PaperLib.Representation.twistedJacquetCoinvariants`, `PaperLib.Representation.twistedJacquetMk`,
  `PaperLib.Representation.twistedJacquetLift`,
  `PaperLib.Representation.twistedJacquetEquivariantSubmodule`,
  `PaperLib.Representation.twistedJacquetLiftEquiv`: $\psi$-twisted Jacquet submodule,
  coinvariant quotient, universal lift, and equivariant linear-map isomorphism.

## Main results

* `PaperLib.GroupExtension.isCentral_iff_forall_inl_mul_comm`,
  `PaperLib.GroupExtension.IsCentral.mul_inl_comm`,
  `PaperLib.GroupExtension.IsCentral.conj_inl_eq`,
  `PaperLib.GroupExtension.IsCentral.relabelKer`,
  `PaperLib.GroupExtension.IsCentral.relabelQuotient`: elementwise commutation, conjugation
  invariance, and relabeling stability for central extensions.
* `PaperLib.Representation.IsGenuineAlong.comp_characterTwist`,
  `PaperLib.Representation.IsGenuineAlong.isGenuineLevi_jacquet`,
  `PaperLib.Representation.IsGenuineLevi.isGenuineAlong_smoothParabolicInd`,
  `PaperLib.Representation.IsGenuineAlong.smoothParabolicFrobeniusEquiv_apply_mk_inl`: permanence of
  genuineness under character twists, Jacquet restriction, smooth parabolic induction, and Frobenius
  reciprocity.
* `PaperLib.Representation.twistedJacquetSubmodule_one_eq_coinvariants_ker`,
  `PaperLib.Representation.twistedJacquetSubmodule_unipotentRad_one_eq_jacquetSubmodule`,
  `PaperLib.Representation.twistedJacquetSubmodule_eq_top_of_incompatible_filtration`,
  `PaperLib.Representation.subsingleton_twistedJacquetCoinvariants_of_incompatible_filtration`:
  untwisted specialization and incompatible-filtration vanishing for twisted Jacquet coinvariants.

## References

* Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive groups by $K_2$*,
  Publications Mathématiques de l'IHÉS 94 (2001), 5–85, DOI `10.1007/s10240-001-8192-2`.
* Hideya Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Annales Scientifiques de l'École Normale Supérieure (4) 2 (1969), 1–62,
  DOI `10.24033/asens.1174`.
* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511609572`.
* Stephen S. Gelbart, *Automorphic Forms on Adele Groups*, Annals of Mathematics Studies 83,
  Princeton University Press, 1975, DOI `10.1515/9781400881611`.
-/

public section

/-! ### Central group extensions -/

namespace PaperLib.GroupExtension

open _root_.GroupExtension

section CentralAPI

variable {A E G : Type*} [Group A] [Group E] [Group G]

/-- A group extension $1 \to A \xrightarrow{\iota} E \to G \to 1$ is central if and only if
$\iota(a) e = e \iota(a)$ for all $a \in A$ and $e \in E$. -/
theorem isCentral_iff_forall_inl_mul_comm (S : _root_.GroupExtension A E G) :
    S.IsCentral ↔ ∀ (a : A) (e : E), S.inl a * e = e * S.inl a := by
  rw [isCentral_iff]
  constructor
  · intro h a e
    exact (Subgroup.mem_center_iff.mp (h ⟨a, rfl⟩) e).symm
  · intro h x hx
    rcases hx with ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun e ↦ (h a e).symm

/-- Right-to-left commutation $e \iota(a) = \iota(a) e$ in a central group extension. -/
theorem IsCentral.mul_inl_comm {S : _root_.GroupExtension A E G} (hS : S.IsCentral) (e : E)
    (a : A) :
    e * S.inl a = S.inl a * e :=
  (hS.inl_mul_comm a e).symm

/-- Conjugating $\iota(a)$ by any element $e \in E$ in a central extension fixes $\iota(a)$. -/
theorem IsCentral.conj_inl_eq {S : _root_.GroupExtension A E G} (hS : S.IsCentral) (e : E)
    (a : A) :
    e * S.inl a * e⁻¹ = S.inl a := by
  rw [IsCentral.mul_inl_comm hS e a, mul_inv_cancel_right]

/-- Relabeling the kernel along a multiplicative equivalence preserves
`GroupExtension.IsCentral`. -/
theorem IsCentral.relabelKer {A' : Type*} [Group A'] {S : _root_.GroupExtension A E G}
    (hS : S.IsCentral) (eA : A' ≃* A) : (S.relabelKer eA).IsCentral := by
  rw [isCentral_iff_forall_inl_mul_comm]
  intro a' e
  rw [relabelKer_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact hS.inl_mul_comm (eA a') e

/-- Relabeling the quotient along a multiplicative equivalence preserves
`GroupExtension.IsCentral`. -/
theorem IsCentral.relabelQuotient {G' : Type*} [Group G'] {S : _root_.GroupExtension A E G}
    (hS : S.IsCentral) (eG : G ≃* G') : (S.relabelQuotient eG).IsCentral := by
  rw [isCentral_iff_forall_inl_mul_comm]
  intro a e
  rw [relabelQuotient_inl]
  exact hS.inl_mul_comm a e

end CentralAPI

end PaperLib.GroupExtension

/-! ### Genuine representations along central extensions, Jacquet restriction, and induction -/

namespace PaperLib.Representation

open _root_.Representation

section GenuineDefs

variable {k A E G M V V₁ V₂ W W₁ W₂ : Type*} [CommRing k]
  [Group A] [Group E] [Group G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup W] [Module k W] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]

/-- A $k$-linear representation $\rho$ of $E$ on $V$ is $\vartheta$-genuine along a group extension
$S : 1 \to A \xrightarrow{\iota} E \to G \to 1$ if $\rho(\iota(a))v = \vartheta(a) \cdot v$ for
every $a \in A$ and $v \in V$. -/
def IsGenuineAlong (S : _root_.GroupExtension A E G) (ϑ : A →* kˣ)
    (ρ : _root_.Representation k E V) : Prop :=
  ∀ (a : A) (v : V), ρ (S.inl a) v = (ϑ a : kˣ) • v

/-- Definitional equality for `PaperLib.Representation.IsGenuineAlong`. -/
theorem isGenuineAlong_def (S : _root_.GroupExtension A E G) (ϑ : A →* kˣ)
    (ρ : _root_.Representation k E V) :
    IsGenuineAlong S ϑ ρ = ∀ (a : A) (v : V), ρ (S.inl a) v = (ϑ a : kˣ) • v := by
  rfl

/-- Characterization of `PaperLib.Representation.IsGenuineAlong` by pointwise scalar action on
$\iota(A)$. -/
@[grind =]
theorem isGenuineAlong_iff {S : _root_.GroupExtension A E G} {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E V} :
    IsGenuineAlong S ϑ ρ ↔ ∀ (a : A) (v : V), ρ (S.inl a) v = (ϑ a : kˣ) • v := by
  rfl

/-- Pointwise evaluation of a $\vartheta$-genuine representation on a kernel element $\iota(a)$. -/
theorem IsGenuineAlong.apply_inl {S : _root_.GroupExtension A E G} {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E V} (hρ : IsGenuineAlong S ϑ ρ) (a : A) (v : V) :
    ρ (S.inl a) v = (ϑ a : kˣ) • v := by
  exact hρ a v

/-- Linear-map identity $\rho(\iota(a)) = \vartheta(a) \cdot \mathrm{id}_V$ for a
$\vartheta$-genuine representation. -/
theorem IsGenuineAlong.map_inl {S : _root_.GroupExtension A E G} {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E V} (hρ : IsGenuineAlong S ϑ ρ) (a : A) :
    ρ (S.inl a) = (ϑ a : kˣ) • LinearMap.id :=
  LinearMap.ext fun v ↦ hρ.apply_inl a v

/-- Forward transfer of `IsGenuineAlong` across an equivalence of $E$-representations. -/
theorem IsGenuineAlong.of_equiv {S : _root_.GroupExtension A E G} {ϑ : A →* kˣ}
    {ρ₁ : _root_.Representation k E V₁} {ρ₂ : _root_.Representation k E V₂}
    (hρ : IsGenuineAlong S ϑ ρ₁) (e : ρ₁.Equiv ρ₂) :
    IsGenuineAlong S ϑ ρ₂ := by
  intro a v₂
  have h1 := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (S.inl a)) (e.symm v₂)
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap,
    _root_.Representation.Equiv.coe_toIntertwiningMap, e.apply_symm_apply] at h1
  rw [← h1, hρ.apply_inl a (e.symm v₂), Units.smul_def, map_smul, e.apply_symm_apply,
    ← Units.smul_def]

/-- Equivalent representations of $E$ are simultaneously $\vartheta$-genuine along $S$. -/
theorem Equiv.isGenuineAlong_iff {S : _root_.GroupExtension A E G} {ϑ : A →* kˣ}
    {ρ₁ : _root_.Representation k E V₁} {ρ₂ : _root_.Representation k E V₂}
    (e : ρ₁.Equiv ρ₂) :
    IsGenuineAlong S ϑ ρ₁ ↔ IsGenuineAlong S ϑ ρ₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Forward transfer of `IsGenuineAlong` across an equivalence of group extensions. -/
theorem IsGenuineAlong.of_extensionEquiv {E' : Type*} [Group E']
    {S : _root_.GroupExtension A E G} {S' : _root_.GroupExtension A E' G} {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E' V} (F : S.Equiv S')
    (hρ : IsGenuineAlong S ϑ (ρ.comp F.toMulEquiv.toMonoidHom)) :
    IsGenuineAlong S' ϑ ρ := by
  intro a v
  have ha := hρ.apply_inl a v
  simpa [MonoidHom.comp_apply, F.map_inl] using ha

/-- Precomposing a $\vartheta$-genuine representation with `GroupExtension.characterTwist` along
any character $\chi : G \to^* A$ preserves $\vartheta$-genuineness. -/
theorem IsGenuineAlong.comp_characterTwist {S : _root_.GroupExtension A E G} (hS : S.IsCentral)
    {ϑ : A →* kˣ} {ρ : _root_.Representation k E V} (hρ : IsGenuineAlong S ϑ ρ) (χ : G →* A) :
    IsGenuineAlong S ϑ
      (ρ.comp (_root_.GroupExtension.characterTwist S (S.isCentral_iff.mp hS) χ).toMonoidHom) := by
  intro a v
  change ρ (_root_.GroupExtension.characterTwist S (S.isCentral_iff.mp hS) χ (S.inl a)) v =
    (ϑ a : kˣ) • v
  rw [_root_.GroupExtension.characterTwist_inl, hρ.apply_inl]

/-- Given a subgroup $P \le E$ containing $\iota(A)$ and a Levi homomorphism $\pi : P \to^* M$, a
representation $\sigma$ of $M$ on $W$ is $(\pi, \vartheta)$-genuine along $S$ if
$\sigma(\pi(\iota(a)))w = \vartheta(a) \cdot w$ for every $a \in A$ and $w \in W$. -/
def IsGenuineLevi (S : _root_.GroupExtension A E G) (P : Subgroup E) (hinl : ∀ a : A, S.inl a ∈ P)
    (π : P →* M) (ϑ : A →* kˣ) (σ : _root_.Representation k M W) : Prop :=
  ∀ (a : A) (w : W), σ (π ⟨S.inl a, hinl a⟩) w = (ϑ a : kˣ) • w

/-- Definitional equality for `PaperLib.Representation.IsGenuineLevi`. -/
theorem isGenuineLevi_def (S : _root_.GroupExtension A E G) (P : Subgroup E)
    (hinl : ∀ a : A, S.inl a ∈ P) (π : P →* M) (ϑ : A →* kˣ)
    (σ : _root_.Representation k M W) :
    IsGenuineLevi S P hinl π ϑ σ =
      ∀ (a : A) (w : W), σ (π ⟨S.inl a, hinl a⟩) w = (ϑ a : kˣ) • w := by
  rfl

/-- Characterization of `PaperLib.Representation.IsGenuineLevi` by pointwise scalar action on
$\pi(\iota(A))$. -/
@[grind =]
theorem isGenuineLevi_iff {S : _root_.GroupExtension A E G} {P : Subgroup E}
    {hinl : ∀ a : A, S.inl a ∈ P} {π : P →* M} {ϑ : A →* kˣ}
    {σ : _root_.Representation k M W} :
    IsGenuineLevi S P hinl π ϑ σ ↔
      ∀ (a : A) (w : W), σ (π ⟨S.inl a, hinl a⟩) w = (ϑ a : kˣ) • w := by
  rfl

/-- Pointwise evaluation of a $(\pi, \vartheta)$-genuine Levi representation at $\pi(\iota(a))$. -/
theorem IsGenuineLevi.apply_pi_inl {S : _root_.GroupExtension A E G} {P : Subgroup E}
    {hinl : ∀ a : A, S.inl a ∈ P} {π : P →* M} {ϑ : A →* kˣ} {σ : _root_.Representation k M W}
    (hσ : IsGenuineLevi S P hinl π ϑ σ) (a : A) (w : W) :
    σ (π ⟨S.inl a, hinl a⟩) w = (ϑ a : kˣ) • w := by
  exact hσ a w

/-- Forward transfer of `IsGenuineLevi` across an equivalence of $M$-representations. -/
theorem IsGenuineLevi.of_equiv {S : _root_.GroupExtension A E G} {P : Subgroup E}
    {hinl : ∀ a : A, S.inl a ∈ P} {π : P →* M} {ϑ : A →* kˣ}
    {σ₁ : _root_.Representation k M W₁} {σ₂ : _root_.Representation k M W₂}
    (hσ : IsGenuineLevi S P hinl π ϑ σ₁) (e : σ₁.Equiv σ₂) :
    IsGenuineLevi S P hinl π ϑ σ₂ := by
  intro a w₂
  have h1 := LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining' (π ⟨S.inl a, hinl a⟩)) (e.symm w₂)
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap,
    _root_.Representation.Equiv.coe_toIntertwiningMap, e.apply_symm_apply] at h1
  rw [← h1, hσ.apply_pi_inl a (e.symm w₂), Units.smul_def, map_smul, e.apply_symm_apply,
    ← Units.smul_def]

/-- Equivalent representations of $M$ are simultaneously $(\pi, \vartheta)$-genuine. -/
theorem Equiv.isGenuineLevi_iff {S : _root_.GroupExtension A E G} {P : Subgroup E}
    {hinl : ∀ a : A, S.inl a ∈ P} {π : P →* M} {ϑ : A →* kˣ}
    {σ₁ : _root_.Representation k M W₁} {σ₂ : _root_.Representation k M W₂} (e : σ₁.Equiv σ₂) :
    IsGenuineLevi S P hinl π ϑ σ₁ ↔ IsGenuineLevi S P hinl π ϑ σ₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- If $\rho$ is $\vartheta$-genuine along $S$ and the normalizing character
$\delta : M \to^* k^\times$ satisfies $\delta(\pi(\iota(a))) = 1$ for all $a \in A$, then the
$\delta$-normalized Jacquet module `Representation.jacquet` is $(\pi, \vartheta)$-genuine on $M$. -/
theorem IsGenuineAlong.isGenuineLevi_jacquet {S : _root_.GroupExtension A E G} {P : Subgroup E}
    (hinl : ∀ a : A, S.inl a ∈ P) {π : P →* M} (hπ : Function.Surjective π)
    {δ : M →* kˣ} (hδ : ∀ a : A, δ (π ⟨S.inl a, hinl a⟩) = 1) {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E V} (hρ : IsGenuineAlong S ϑ ρ) :
    IsGenuineLevi S P hinl π ϑ (jacquet P π hπ δ ρ) := by
  intro a q
  induction q using Coinvariants.induction_on with | h v => ?_
  rw [jacquet_apply_mk P π hπ δ ρ ⟨S.inl a, hinl a⟩ v, hδ a, inv_one, one_smul]
  change Coinvariants.mk _ (ρ (S.inl a) v) = (ϑ a : kˣ) • Coinvariants.mk _ v
  rw [hρ.apply_inl a v, LinearMap.map_smul_of_tower]

end GenuineDefs

section GenuineSmoothParabolic

variable {k A E G M V W : Type*} [CommRing k] [Group A] [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] [Group G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- If $S$ is a central group extension, $\sigma$ is $(\pi, \vartheta)$-genuine on $M$, and the
normalizing character $\delta : M \to^* k^\times$ is trivial on $\pi(\iota(A))$, then the
$\delta$-normalized smooth parabolically induced representation `Representation.smoothParabolicInd`
is $\vartheta$-genuine along $S$. -/
theorem IsGenuineLevi.isGenuineAlong_smoothParabolicInd {S : _root_.GroupExtension A E G}
    (hS : S.IsCentral) {P : Subgroup E} (hinl : ∀ a : A, S.inl a ∈ P) (π : P →* M)
    {δ : M →* kˣ} (hδ : ∀ a : A, δ (π ⟨S.inl a, hinl a⟩) = 1) {ϑ : A →* kˣ}
    {σ : _root_.Representation k M W} (hσ : IsGenuineLevi S P hinl π ϑ σ) :
    IsGenuineAlong S ϑ (smoothParabolicInd P π δ σ) := by
  intro a f
  ext g
  rw [coe_smoothParabolicInd_apply, PaperLib.GroupExtension.IsCentral.mul_inl_comm hS g a]
  have hleft := (mem_smoothParabolicIndSubmodule_iff.mp f.property).1 ⟨S.inl a, hinl a⟩ g
  change (f : E → W) (S.inl a * g) = _ at hleft
  rw [hleft, hδ a, one_smul, hσ.apply_pi_inl a ((f : E → W) g)]
  rfl

/-- Under normalized Frobenius reciprocity `Representation.smoothParabolicFrobeniusEquiv`, any
$E$-intertwiner $\Phi : V \to \mathrm{Ind}_{P, \delta}^{\mathrm{sm}}(\sigma)$ from a smooth
$\vartheta$-genuine representation $\rho$ maps the coinvariant class of $\rho(\iota(a))v$ to
$\vartheta(a) \cdot (\Phi v)(1)$. -/
theorem IsGenuineAlong.smoothParabolicFrobeniusEquiv_apply_mk_inl
    {S : _root_.GroupExtension A E G} (P : Subgroup E) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ϑ : A →* kˣ}
    {ρ : _root_.Representation k E V} (hρ : ρ.IsSmooth) (hgen : IsGenuineAlong S ϑ ρ)
    (σ : _root_.Representation k M W) (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ))
    (a : A) (v : V) :
    smoothParabolicFrobeniusEquiv P π hπ δ hρ σ Φ
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (S.inl a) v)) =
      (ϑ a : kˣ) • (Φ v : E → W) 1 := by
  rw [hgen.apply_inl a v, Units.smul_def, map_smul, map_smul,
    smoothParabolicFrobeniusEquiv_apply_mk, ← Units.smul_def]

end GenuineSmoothParabolic

section GenuineWitnesses

private def unitsCastRatHom : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

private def signScalarRep : _root_.Representation ℚ (Multiplicative ℤ × ℤˣ) ℚ where
  toFun x := (unitsCastRatHom x.2 : ℚˣ) • LinearMap.id
  map_one' := by
    apply LinearMap.ext
    intro v
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    simp [map_mul, mul_smul]

-- Nontrivial positive witness for `PaperLib.Representation.IsGenuineAlong`.
example :
    ∃ (E V : Type) (_ : Group E) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ)) (ϑ : ℤˣ →* ℚˣ)
      (ρ : _root_.Representation ℚ E V),
      S.IsCentral ∧ ϑ (-1 : ℤˣ) ≠ 1 ∧ IsGenuineAlong S ϑ ρ := by
  refine ⟨Multiplicative ℤ × ℤˣ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    _root_.GroupExtension.prod ℤˣ (Multiplicative ℤ), unitsCastRatHom, signScalarRep,
    _root_.GroupExtension.isCentral_prod ℤˣ (Multiplicative ℤ), ?_, ?_⟩
  · intro h
    have hval := congrArg Units.val h
    norm_num [unitsCastRatHom] at hval
  · intro a v
    change signScalarRep ((_root_.GroupExtension.prod ℤˣ (Multiplicative ℤ)).inl a) v = _
    simp [signScalarRep]

-- Nontrivial negative witness for `PaperLib.Representation.IsGenuineAlong`.
example :
    ∃ (E V : Type) (_ : Group E) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ)) (ϑ : ℤˣ →* ℚˣ)
      (ρ : _root_.Representation ℚ E V),
      S.IsCentral ∧ ¬ IsGenuineAlong S ϑ ρ := by
  refine ⟨Multiplicative ℤ × ℤˣ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    _root_.GroupExtension.prod ℤˣ (Multiplicative ℤ), unitsCastRatHom,
    _root_.Representation.trivial ℚ (Multiplicative ℤ × ℤˣ) ℚ,
    _root_.GroupExtension.isCentral_prod ℤˣ (Multiplicative ℤ), ?_⟩
  rw [isGenuineAlong_iff]
  intro h
  have h1 := h (-1 : ℤˣ) (1 : ℚ)
  norm_num [unitsCastRatHom, Units.smul_def] at h1

-- Nontrivial positive witness for `PaperLib.Representation.IsGenuineLevi` and
-- `PaperLib.Representation.IsGenuineLevi.isGenuineAlong_smoothParabolicInd`.
example :
    ∃ (E M W : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
      (_ : Group M) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : Nontrivial W)
      (S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ)) (P : Subgroup E)
      (hinl : ∀ a : ℤˣ, S.inl a ∈ P) (π : P →* M) (δ : M →* ℚˣ) (ϑ : ℤˣ →* ℚˣ)
      (σ : _root_.Representation ℚ M W),
      S.IsCentral ∧ (∀ a : ℤˣ, δ (π ⟨S.inl a, hinl a⟩) = 1) ∧ ϑ (-1 : ℤˣ) ≠ 1 ∧
        IsGenuineLevi S P hinl π ϑ σ ∧
        Nontrivial (smoothParabolicIndSubmodule P π δ σ) ∧
        IsGenuineAlong S ϑ (smoothParabolicInd P π δ σ) := by
  let E := Multiplicative ℤ × ℤˣ
  let tE : TopologicalSpace E := ⊥
  have hdE : DiscreteTopology E := discreteTopology_bot E
  have hgE : IsTopologicalGroup E := ⟨⟩
  let S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ) :=
    _root_.GroupExtension.prod ℤˣ (Multiplicative ℤ)
  have hS : S.IsCentral := _root_.GroupExtension.isCentral_prod ℤˣ (Multiplicative ℤ)
  let P : Subgroup E := ⊤
  have hinl : ∀ a : ℤˣ, S.inl a ∈ P := fun _ ↦ Subgroup.mem_top _
  let π : P →* E := (MonoidHom.id E).comp P.subtype
  let δ : E →* ℚˣ := 1
  have hδ : ∀ a : ℤˣ, δ (π ⟨S.inl a, hinl a⟩) = 1 := fun _ ↦ rfl
  have hσ : IsGenuineLevi S P hinl π unitsCastRatHom signScalarRep := by
    intro a w
    change signScalarRep ((_root_.GroupExtension.prod ℤˣ (Multiplicative ℤ)).inl a) w =
      (unitsCastRatHom a : ℚˣ) • w
    simp [signScalarRep]
  have hf_mem : (fun g : E ↦ (unitsCastRatHom g.snd : ℚˣ) • (1 : ℚ)) ∈
      smoothParabolicIndSubmodule P π δ signScalarRep := by
    rw [mem_smoothParabolicIndSubmodule_iff]
    refine ⟨fun p g ↦ ?_, ⟨⊥, isOpen_discrete _⟩, fun x hx g ↦ ?_⟩
    · change (unitsCastRatHom (p.val.snd * g.snd) : ℚˣ) • (1 : ℚ) =
        (1 : ℚˣ) • ((unitsCastRatHom p.val.snd : ℚˣ) • ((unitsCastRatHom g.snd : ℚˣ) • (1 : ℚ)))
      rw [one_smul, map_mul, mul_smul]
    · have hx1 : x = 1 := hx
      rw [hx1, mul_one]
  have hnt_ind : Nontrivial (smoothParabolicIndSubmodule P π δ signScalarRep) := by
    refine ⟨⟨fun g : E ↦ (unitsCastRatHom g.snd : ℚˣ) • (1 : ℚ), hf_mem⟩, 0, fun h ↦ ?_⟩
    have h1 := congrFun (congrArg Subtype.val h) 1
    norm_num [unitsCastRatHom] at h1
  refine ⟨E, E, ℚ, inferInstance, tE, hgE, inferInstance, inferInstance, inferInstance,
    inferInstance, S, P, hinl, π, δ, unitsCastRatHom, signScalarRep, hS, hδ, ?_, hσ, hnt_ind,
    hσ.isGenuineAlong_smoothParabolicInd hS hinl π hδ⟩
  intro h
  have hval := congrArg Units.val h
  norm_num [unitsCastRatHom] at hval

-- Nontrivial negative witness for `PaperLib.Representation.IsGenuineLevi`.
example :
    ∃ (E M W : Type) (_ : Group E) (_ : Group M)
      (_ : AddCommGroup W) (_ : Module ℚ W) (_ : Nontrivial W)
      (S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ)) (P : Subgroup E)
      (hinl : ∀ a : ℤˣ, S.inl a ∈ P) (π : P →* M) (ϑ : ℤˣ →* ℚˣ)
      (σ : _root_.Representation ℚ M W),
      S.IsCentral ∧ ¬ IsGenuineLevi S P hinl π ϑ σ := by
  let E := Multiplicative ℤ × ℤˣ
  let S : _root_.GroupExtension ℤˣ E (Multiplicative ℤ) :=
    _root_.GroupExtension.prod ℤˣ (Multiplicative ℤ)
  let P : Subgroup E := ⊤
  have hinl : ∀ a : ℤˣ, S.inl a ∈ P := fun _ ↦ Subgroup.mem_top _
  let π : P →* E := (MonoidHom.id E).comp P.subtype
  refine ⟨E, E, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S, P, hinl, π, unitsCastRatHom, _root_.Representation.trivial ℚ E ℚ,
    _root_.GroupExtension.isCentral_prod ℤˣ (Multiplicative ℤ), ?_⟩
  rw [isGenuineLevi_iff]
  intro h
  have h1 := h (-1 : ℤˣ) (1 : ℚ)
  norm_num [unitsCastRatHom, Units.smul_def] at h1

end GenuineWitnesses

/-! ### Twisted Jacquet coinvariants and incompatible filtration vanishing -/

section TwistedJacquet

variable {k E V W : Type*} [CommRing k] [Group E]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Given a subgroup $U \le E$ and a character $\psi : U \to^* k^\times$, the $\psi$-twisted
Jacquet submodule $V(U, \psi) \le V$ of a representation $\rho$ of $E$ on $V$ is the $k$-submodule
spanned by $\{\rho(u)v - \psi(u) \cdot v : u \in U, v \in V\}$. -/
@[expose] def twistedJacquetSubmodule (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    Submodule k V :=
  Submodule.span k (Set.range fun p : U × V ↦ ρ (p.1 : E) p.2 - (ψ p.1 : kˣ) • p.2)

/-- Definitional equality for `PaperLib.Representation.twistedJacquetSubmodule`. -/
theorem twistedJacquetSubmodule_def (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    twistedJacquetSubmodule U ψ ρ =
      Submodule.span k (Set.range fun p : U × V ↦ ρ (p.1 : E) p.2 - (ψ p.1 : kˣ) • p.2) :=
  rfl

/-- Every twisted difference $\rho(u)v - \psi(u) \cdot v$ ($u \in U$, $v \in V$) belongs to
`twistedJacquetSubmodule U ψ ρ`. -/
theorem sub_mem_twistedJacquetSubmodule {U : Subgroup E} {ψ : U →* kˣ}
    (ρ : _root_.Representation k E V) (u : U) (v : V) :
    ρ (u : E) v - (ψ u : kˣ) • v ∈ twistedJacquetSubmodule U ψ ρ :=
  Submodule.subset_span ⟨(u, v), rfl⟩

/-- The $\psi$-twisted Jacquet coinvariant quotient $J_{U, \psi}(V) = V / V(U, \psi)$. -/
abbrev twistedJacquetCoinvariants (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    Type _ :=
  V ⧸ twistedJacquetSubmodule U ψ ρ

/-- Definitional equality for `PaperLib.Representation.twistedJacquetCoinvariants`. -/
theorem twistedJacquetCoinvariants_def (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    twistedJacquetCoinvariants U ψ ρ = (V ⧸ twistedJacquetSubmodule U ψ ρ) :=
  rfl

/-- The canonical $k$-linear quotient projection $V \to J_{U, \psi}(V)$ onto the $\psi$-twisted
Jacquet coinvariants. -/
@[expose] def twistedJacquetMk (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    V →ₗ[k] twistedJacquetCoinvariants U ψ ρ :=
  Submodule.mkQ (twistedJacquetSubmodule U ψ ρ)

/-- Definitional equality for `PaperLib.Representation.twistedJacquetMk`. -/
theorem twistedJacquetMk_def (U : Subgroup E) (ψ : U →* kˣ) (ρ : _root_.Representation k E V) :
    twistedJacquetMk U ψ ρ = Submodule.mkQ (twistedJacquetSubmodule U ψ ρ) :=
  rfl

/-- Surjectivity of `twistedJacquetMk`. -/
theorem twistedJacquetMk_surjective (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    Function.Surjective (twistedJacquetMk U ψ ρ) :=
  Submodule.Quotient.mk_surjective _

/-- A vector $v \in V$ projects to $0$ in $J_{U, \psi}(V)$ iff $v \in V(U, \psi)$. -/
theorem twistedJacquetMk_eq_zero_iff {U : Subgroup E} {ψ : U →* kˣ}
    {ρ : _root_.Representation k E V} {v : V} :
    twistedJacquetMk U ψ ρ v = 0 ↔ v ∈ twistedJacquetSubmodule U ψ ρ :=
  Submodule.Quotient.mk_eq_zero _

/-- Two vectors $v_1, v_2 \in V$ have the same image in $J_{U, \psi}(V)$ iff
$v_1 - v_2 \in V(U, \psi)$. -/
theorem twistedJacquetMk_eq_iff {U : Subgroup E} {ψ : U →* kˣ}
    {ρ : _root_.Representation k E V} {v₁ v₂ : V} :
    twistedJacquetMk U ψ ρ v₁ = twistedJacquetMk U ψ ρ v₂ ↔
      v₁ - v₂ ∈ twistedJacquetSubmodule U ψ ρ :=
  Submodule.Quotient.eq _

/-- In the $\psi$-twisted Jacquet quotient $J_{U, \psi}(V)$, $\rho(u)v$ projects to
$\psi(u) \cdot [v]_{U, \psi}$. -/
@[simp, grind =]
theorem twistedJacquetMk_apply_eq_smul (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) (u : U) (v : V) :
    twistedJacquetMk U ψ ρ (ρ (u : E) v) = (ψ u : kˣ) • twistedJacquetMk U ψ ρ v := by
  rw [← LinearMap.map_smul_of_tower, twistedJacquetMk_eq_iff]
  exact sub_mem_twistedJacquetSubmodule ρ u v

/-- Universal $k$-linear lift from `twistedJacquetCoinvariants U ψ ρ` of a linear map
$f : V \to_k W$ satisfying $f(\rho(u)v) = \psi(u) \cdot f(v)$ for all $u \in U$ and $v \in V$. -/
@[expose] def twistedJacquetLift (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) (f : V →ₗ[k] W)
    (hf : ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v) :
    twistedJacquetCoinvariants U ψ ρ →ₗ[k] W :=
  Submodule.liftQ (twistedJacquetSubmodule U ψ ρ) f <| by
    rw [twistedJacquetSubmodule_def, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf u v, LinearMap.map_smul_of_tower, sub_self]

/-- Definitional equality for `PaperLib.Representation.twistedJacquetLift`. -/
theorem twistedJacquetLift_def (U : Subgroup E) (ψ : U →* kˣ) (ρ : _root_.Representation k E V)
    (f : V →ₗ[k] W) (hf : ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v) :
    twistedJacquetLift U ψ ρ f hf =
      Submodule.liftQ (twistedJacquetSubmodule U ψ ρ) f (by
        rw [twistedJacquetSubmodule_def, Submodule.span_le]
        rintro _ ⟨⟨u, v⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf u v, LinearMap.map_smul_of_tower,
          sub_self]) :=
  rfl

/-- Pointwise compatibility of `twistedJacquetLift` with `twistedJacquetMk`. -/
@[simp, grind =]
theorem twistedJacquetLift_mk (U : Subgroup E) (ψ : U →* kˣ) (ρ : _root_.Representation k E V)
    (f : V →ₗ[k] W) (hf : ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v) (v : V) :
    twistedJacquetLift U ψ ρ f hf (twistedJacquetMk U ψ ρ v) = f v :=
  rfl

/-- Composition compatibility of `twistedJacquetLift` with `twistedJacquetMk`. -/
@[simp]
theorem twistedJacquetLift_comp_mk (U : Subgroup E) (ψ : U →* kˣ) (ρ : _root_.Representation k E V)
    (f : V →ₗ[k] W) (hf : ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v) :
    (twistedJacquetLift U ψ ρ f hf).comp (twistedJacquetMk U ψ ρ) = f :=
  rfl

/-- Extensionality for $k$-linear maps out of `twistedJacquetCoinvariants U ψ ρ`. -/
theorem twistedJacquetCoinvariants_hom_ext {U : Subgroup E} {ψ : U →* kˣ}
    {ρ : _root_.Representation k E V} {g₁ g₂ : twistedJacquetCoinvariants U ψ ρ →ₗ[k] W}
    (h : g₁.comp (twistedJacquetMk U ψ ρ) = g₂.comp (twistedJacquetMk U ψ ρ)) :
    g₁ = g₂ :=
  Submodule.linearMap_qext _ h

end TwistedJacquet

section TwistedJacquetEquiv

variable {k E V : Type*} (W : Type*) [CommRing k] [Group E]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The $k$-submodule of $(U, \psi)$-equivariant $k$-linear maps $f : V \to_k W$ satisfying
$f(\rho(u)v) = \psi(u) \cdot f(v)$ for all $u \in U$ and $v \in V$. -/
@[expose] def twistedJacquetEquivariantSubmodule (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    Submodule k (V →ₗ[k] W) where
  carrier := {f : V →ₗ[k] W | ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v}
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ u v := by simp [hf₁ u v, hf₂ u v, smul_add]
  smul_mem' c f hf u v := by
    simp only [LinearMap.smul_apply, hf u v]
    exact smul_comm c (ψ u) (f v)

/-- Definitional carrier equality for
`PaperLib.Representation.twistedJacquetEquivariantSubmodule`. -/
theorem twistedJacquetEquivariantSubmodule_def (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    (twistedJacquetEquivariantSubmodule W U ψ ρ : Set (V →ₗ[k] W)) =
      {f : V →ₗ[k] W | ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v} :=
  rfl

variable {W} in
/-- Membership characterization for `PaperLib.Representation.twistedJacquetEquivariantSubmodule`. -/
@[grind =]
theorem mem_twistedJacquetEquivariantSubmodule_iff {U : Subgroup E} {ψ : U →* kˣ}
    {ρ : _root_.Representation k E V} {f : V →ₗ[k] W} :
    f ∈ twistedJacquetEquivariantSubmodule W U ψ ρ ↔
      ∀ (u : U) (v : V), f (ρ (u : E) v) = (ψ u : kˣ) • f v :=
  Iff.rfl

/-- Universal property of $\psi$-twisted Jacquet coinvariants as a $k$-linear isomorphism between
$\mathrm{Hom}_k(J_{U, \psi}(V), W)$ and `twistedJacquetEquivariantSubmodule W U ψ ρ`. -/
@[expose] def twistedJacquetLiftEquiv (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) :
    (twistedJacquetCoinvariants U ψ ρ →ₗ[k] W) ≃ₗ[k]
      twistedJacquetEquivariantSubmodule W U ψ ρ where
  toFun g :=
    ⟨g.comp (twistedJacquetMk U ψ ρ), fun u v ↦ by
      simp only [LinearMap.comp_apply, twistedJacquetMk_apply_eq_smul,
        LinearMap.map_smul_of_tower]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun f := twistedJacquetLift U ψ ρ f.1 f.2
  left_inv g := twistedJacquetCoinvariants_hom_ext rfl
  right_inv _ := Subtype.ext rfl

variable {W} in
/-- Underlying linear map of `twistedJacquetLiftEquiv` applied to $g : J_{U, \psi}(V) \to_k W$. -/
@[simp, grind =]
theorem coe_twistedJacquetLiftEquiv_apply (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) (g : twistedJacquetCoinvariants U ψ ρ →ₗ[k] W) :
    (twistedJacquetLiftEquiv W U ψ ρ g : V →ₗ[k] W) =
      g.comp (twistedJacquetMk U ψ ρ) :=
  rfl

variable {W} in
/-- Inverse evaluation of `twistedJacquetLiftEquiv` via `twistedJacquetLift`. -/
@[simp, grind =]
theorem twistedJacquetLiftEquiv_symm_apply (U : Subgroup E) (ψ : U →* kˣ)
    (ρ : _root_.Representation k E V) (f : twistedJacquetEquivariantSubmodule W U ψ ρ) :
    (twistedJacquetLiftEquiv W U ψ ρ).symm f = twistedJacquetLift U ψ ρ f.1 f.2 :=
  rfl

end TwistedJacquetEquiv

section TwistedJacquetUntwisted

variable {k E V : Type*} [CommRing k] [Group E] [AddCommGroup V] [Module k V]

/-- At the trivial character $\psi = 1$, `twistedJacquetSubmodule U 1 ρ` coincides with the
untwisted coinvariant kernel `Coinvariants.ker (ρ.comp U.subtype)`. -/
@[simp]
theorem twistedJacquetSubmodule_one_eq_coinvariants_ker (U : Subgroup E)
    (ρ : _root_.Representation k E V) :
    twistedJacquetSubmodule U (1 : U →* kˣ) ρ = Coinvariants.ker (ρ.comp U.subtype) := by
  rw [twistedJacquetSubmodule_def, Coinvariants.ker]
  congr 1
  ext x
  simp only [Set.mem_range, MonoidHom.one_apply, one_smul, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

/-- For a subgroup $P \le E$ and homomorphism $\pi : P \to^* M$, the untwisted
`twistedJacquetSubmodule` along `unipotentRad P π` equals `jacquetSubmodule P π ρ`. -/
theorem twistedJacquetSubmodule_unipotentRad_one_eq_jacquetSubmodule {M : Type*} [Group M]
    (P : Subgroup E) (π : P →* M) (ρ : _root_.Representation k E V) :
    twistedJacquetSubmodule (unipotentRad P π) 1 ρ = jacquetSubmodule P π ρ := by
  rw [twistedJacquetSubmodule_one_eq_coinvariants_ker, jacquetSubmodule_def]

end TwistedJacquetUntwisted

section IncompatibleFiltration

/-- If a representation $\rho$ of $E$ on an $R$-module $V$ carries an exhaustive finite submodule
filtration $\bot = F_0, \dots, F_m = \top$ such that at every step $i < m$ some $u \in U$ acts on
$F_{i + 1} / F_i$ by a scalar $c \in R$ with $c - \psi(u) \in R^\times$, then the $\psi$-twisted
Jacquet submodule spans $V$ (`twistedJacquetSubmodule U ψ ρ = ⊤`). -/
theorem twistedJacquetSubmodule_eq_top_of_incompatible_filtration
    {R E V : Type*} [CommRing R] [Group E] [AddCommGroup V] [Module R V]
    {U : Subgroup E} {ψ : U →* Rˣ} {ρ : _root_.Representation R E V} {m : ℕ}
    (F : Fin (m + 1) → Submodule R V) (hbot : F 0 = ⊥) (htop : F (Fin.last m) = ⊤)
    (hincompat : ∀ i : Fin m, ∃ (u : U) (c : R), IsUnit (c - (ψ u : Rˣ)) ∧
      ∀ v ∈ F i.succ, ρ (u : E) v - c • v ∈ F i.castSucc) :
    twistedJacquetSubmodule U ψ ρ = ⊤ := by
  have hF : ∀ (r : ℕ) (hr : r ≤ m), F ⟨r, Nat.lt_succ_of_le hr⟩ ≤
      twistedJacquetSubmodule U ψ ρ := by
    intro r hr
    induction r with
    | zero =>
      change F 0 ≤ twistedJacquetSubmodule U ψ ρ
      rw [hbot]
      exact bot_le
    | succ r ih =>
      have hlt : r < m := Nat.lt_of_succ_le hr
      let idx : Fin m := ⟨r, hlt⟩
      obtain ⟨u, c, hunit, hstep⟩ := hincompat idx
      obtain ⟨u_unit, hu_unit⟩ := hunit
      intro v hv
      have h1 : ρ (u : E) v - (ψ u : Rˣ) • v ∈ twistedJacquetSubmodule U ψ ρ :=
        sub_mem_twistedJacquetSubmodule ρ u v
      have h2 : ρ (u : E) v - c • v ∈ twistedJacquetSubmodule U ψ ρ :=
        ih (Nat.le_of_lt hlt) (hstep v hv)
      have hdiff : (c - (ψ u : Rˣ)) • v =
          (ρ (u : E) v - (ψ u : Rˣ) • v) - (ρ (u : E) v - c • v) := by
        rw [Units.smul_def, sub_smul]
        abel
      have hsmul : (u_unit : R) • v ∈ twistedJacquetSubmodule U ψ ρ := by
        rw [hu_unit, hdiff]
        exact Submodule.sub_mem _ h1 h2
      have hinv := Submodule.smul_mem (twistedJacquetSubmodule U ψ ρ) (↑u_unit⁻¹ : R) hsmul
      rwa [smul_smul, Units.inv_mul, one_smul] at hinv
  exact top_unique (htop ▸ hF m le_rfl)

/-- If a representation $\rho$ of $E$ on an $R$-module $V$ carries an exhaustive finite submodule
filtration $\bot = F_0, \dots, F_m = \top$ whose graded steps act by scalars $c_i \in R$ with
$c_i - \psi(u_i) \in R^\times$, then the $\psi$-twisted Jacquet coinvariant quotient
$J_{U, \psi}(V)$ vanishes (`Subsingleton`). -/
theorem subsingleton_twistedJacquetCoinvariants_of_incompatible_filtration
    {R E V : Type*} [CommRing R] [Group E] [AddCommGroup V] [Module R V]
    {U : Subgroup E} {ψ : U →* Rˣ} {ρ : _root_.Representation R E V} {m : ℕ}
    (F : Fin (m + 1) → Submodule R V) (hbot : F 0 = ⊥) (htop : F (Fin.last m) = ⊤)
    (hincompat : ∀ i : Fin m, ∃ (u : U) (c : R), IsUnit (c - (ψ u : Rˣ)) ∧
      ∀ v ∈ F i.succ, ρ (u : E) v - c • v ∈ F i.castSucc) :
    Subsingleton (twistedJacquetCoinvariants U ψ ρ) :=
  Submodule.Quotient.subsingleton_iff.mpr
    (twistedJacquetSubmodule_eq_top_of_incompatible_filtration F hbot htop hincompat)

-- Nontrivial active witness for `twistedJacquetSubmodule_eq_top_of_incompatible_filtration`.
example :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (U : Subgroup ℤˣ) (ψ : U →* ℚˣ) (ρ : _root_.Representation ℚ ℤˣ V)
      (F : Fin 2 → Submodule ℚ V),
      F 0 = ⊥ ∧ F (Fin.last 1) = ⊤ ∧
        (∀ i : Fin 1, ∃ (u : U) (c : ℚ), IsUnit (c - (ψ u : ℚˣ)) ∧
          ∀ v ∈ F i.succ, ρ (u : ℤˣ) v - c • v ∈ F i.castSucc) ∧
        twistedJacquetSubmodule U ψ ρ = ⊤ ∧
        Subsingleton (twistedJacquetCoinvariants U ψ ρ) := by
  let U : Subgroup ℤˣ := ⊤
  let ψ : U →* ℚˣ := unitsCastRatHom.comp U.subtype
  let ρ : _root_.Representation ℚ ℤˣ ℚ := _root_.Representation.trivial ℚ ℤˣ ℚ
  let F : Fin 2 → Submodule ℚ ℚ := ![⊥, ⊤]
  have hbot : F 0 = ⊥ := rfl
  have htop : F (Fin.last 1) = ⊤ := rfl
  have hincompat : ∀ i : Fin 1, ∃ (u : U) (c : ℚ), IsUnit (c - (ψ u : ℚˣ)) ∧
      ∀ v ∈ F i.succ, ρ (u : ℤˣ) v - c • v ∈ F i.castSucc := by
    intro i
    fin_cases i
    refine ⟨⟨-1, Subgroup.mem_top _⟩, 1, ?_, fun v _ ↦ ?_⟩
    · have h2 : (1 : ℚ) - (ψ ⟨-1, Subgroup.mem_top _⟩ : ℚˣ) = 2 := by
        norm_num [ψ, unitsCastRatHom]
      rw [h2]
      exact isUnit_iff_ne_zero.mpr two_ne_zero
    · change (v - (1 : ℚ) • v) ∈ F 0
      simp [F]
  exact ⟨ℚ, inferInstance, inferInstance, inferInstance, U, ψ, ρ, F, hbot, htop, hincompat,
    twistedJacquetSubmodule_eq_top_of_incompatible_filtration F hbot htop hincompat,
    subsingleton_twistedJacquetCoinvariants_of_incompatible_filtration F hbot htop hincompat⟩

end IncompatibleFiltration

end PaperLib.Representation

end
