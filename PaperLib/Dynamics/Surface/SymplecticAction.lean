module

public import PaperLib.Dynamics.Surface.CoveringHomology
public import PaperLib.Dynamics.Surface.VeechGroup.Basic
public import PaperLib.Dynamics.Surface.VeechGroup.Descent

/-!
# Symplectic Homology Representation of Combinatorial Affine Groups

Building on `CoveringHomology` and `VeechGroup`, this module constructs the Schreier chain action
of intertwining pairs and `Origami.AffineLiftSubgroup` on $C_1(O; R)$, proves preservation of
$Z_1(O; R)$ and $B_1(O; R)$ on arbitrary square sets, shows via a chain homotopy that inner
monodromy lifts $\iota_O(u) = (\mathrm{conj}(u), \rho_O(u))$ act trivially on $H_1(O; R)$, and
descends the action to $\rho_{O, R}^{\mathrm{hom}} : \mathrm{Aff}(O) \to^* \mathrm{Aut}_R(H_1)$.
It establishes holonomy equivariance, invariance of $H_1^{(0)}$ and $H_1^{\mathrm{st}}$, covering
pushforward and pullback equivariance, and symplecticity for $\omega_O$.

## Main declarations

- `Dynamics.Origami.affChainMap`, `Dynamics.Origami.affLiftChainMap`,
  `Dynamics.Origami.affLiftHomologyRep`, `Dynamics.Origami.affHomologyRep`: Schreier $1$-chain
  actions and homological representation $\rho_{O, R}^{\mathrm{hom}}$.
- `Dynamics.Origami.affLiftChainMap_innerAffineHom_sub_id`,
  `Dynamics.Origami.affLiftHomologyRep_innerAffineHom`: chain homotopy and inner triviality.
- `Dynamics.Origami.holonomyMap_affHomologyRep`,
  `Dynamics.Origami.map_affHomologyRep_zeroHolonomySubmodule`,
  `Dynamics.Origami.map_affHomologyRep_stdHolonomySubmodule`: holonomy equivariance and invariant
  holonomy submodules.
- `Dynamics.Origami.AffDescendsAlong.affHomologyRep_homologyPushforward`,
  `Dynamics.Origami.AffDescendsAlong.affHomologyRep_homologyPullback`: covering equivariance.
- `Dynamics.Origami.chainIntersectionPairing_affLiftChainMap_of_mem_cycle1`,
  `Dynamics.Origami.intersectionForm_affHomologyRep`,
  `Dynamics.Origami.exists_nontrivial_affHomologyRep_ne_one`: symplecticity and `[Nontrivial]`
  non-vacuity witness.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Schreier Chain Action and Homological Representation of `Aff(O)` -/

section HomologicalRepresentation

variable {Sq : Type*}

/-- Schreier $1$-chain map $\Phi_{\varphi, \tau} : C_1(O; R) \to_R C_1(O; R)$ associated to
$\varphi \in \mathrm{Aut}(F_2)$ and $\tau \in \mathrm{Sym}(\mathrm{Sq})$, sending each basis edge
$e_{s, i}$ to $c_O(\varphi(x_i), \tau(s))$. -/
noncomputable def affChainMap (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq) : O.Chain1 R →ₗ[R] O.Chain1 R :=
  Finsupp.linearCombination R fun e ↦ O.schreierChain R (φ (FreeGroup.of e.2)) (τ e.1)

/-- Definitional unfolding of `Origami.affChainMap`. -/
lemma affChainMap_def (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq) :
    O.affChainMap R φ τ =
      Finsupp.linearCombination R fun e ↦ O.schreierChain R (φ (FreeGroup.of e.2)) (τ e.1) := rfl

/-- Evaluation of `O.affChainMap R φ τ` on a single chain generator `Finsupp.single (s, i) r`. -/
@[simp, grind =]
lemma affChainMap_single (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq) (s : Sq) (i : Fin 2) (r : R) :
    O.affChainMap R φ τ (Finsupp.single (s, i) r) =
      r • O.schreierChain R (φ (FreeGroup.of i)) (τ s) := by simp [affChainMap_def]

/-- Evaluation of `O.affChainMap R φ τ` on a cellular $1$-chain basis element $e_{s, i}$. -/
@[simp, grind =]
lemma affChainMap_chain1Basis (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq) (s : Sq) (i : Fin 2) :
    O.affChainMap R φ τ (O.chain1Basis R s i) = O.schreierChain R (φ (FreeGroup.of i)) (τ s) := by
  rw [O.chain1Basis_def, affChainMap_single, one_smul]

/-- For an intertwining pair $(\varphi, \tau)$, `O.affChainMap R φ τ` maps every Fox–Schreier word
chain $c_O(w, s)$ to $c_O(\varphi(w), \tau(s))$. -/
theorem IsAffineIntertwining.affChainMap_schreierChain {O : Origami Sq}
    {φ : MulAut (FreeGroup (Fin 2))} {τ : Equiv.Perm Sq} (h : O.IsAffineIntertwining φ τ)
    (R : Type*) [CommRing R] (w : FreeGroup (Fin 2)) (s : Sq) :
    O.affChainMap R φ τ (O.schreierChain R w s) = O.schreierChain R (φ w) (τ s) := by
  induction w using FreeGroup.induction_on generalizing s with
  | one => simp
  | of i => rw [O.schreierChain_of, affChainMap_single, one_smul]
  | inv_of i _ =>
    rw [O.schreierChain_inv, map_neg, O.schreierChain_of, affChainMap_single, one_smul,
      h.map_freeMonodromyHom, map_inv, O.schreierChain_inv, map_inv]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O.schreierChain_mul, map_add, ih₁, ih₂, h.map_freeMonodromyHom, map_mul,
      O.schreierChain_mul]

/-- The identity pair $(1, 1)$ induces the identity linear map on $C_1(O; R)$. -/
@[simp, grind =]
lemma affChainMap_one (O : Origami Sq) (R : Type*) [CommRing R] :
    O.affChainMap R 1 1 = LinearMap.id :=
  Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by simp

/-- Composition law for `Origami.affChainMap` when the left pair intertwines $O$. -/
theorem IsAffineIntertwining.affChainMap_mul {O : Origami Sq}
    {φ₁ : MulAut (FreeGroup (Fin 2))} {τ₁ : Equiv.Perm Sq} (h₁ : O.IsAffineIntertwining φ₁ τ₁)
    (φ₂ : MulAut (FreeGroup (Fin 2))) (τ₂ : Equiv.Perm Sq) (R : Type*) [CommRing R] :
    O.affChainMap R (φ₁ * φ₂) (τ₁ * τ₂) =
      (O.affChainMap R φ₁ τ₁).comp (O.affChainMap R φ₂ τ₂) :=
  Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by
    simp [MulAut.mul_apply, Equiv.Perm.mul_apply, h₁.affChainMap_schreierChain]

/-- An intertwining pair $(\varphi, \tau)$ intertwines $\partial_1$ with
`Finsupp.lmapDomain R R τ`. -/
theorem IsAffineIntertwining.boundary1_comp_affChainMap {O : Origami Sq}
    {φ : MulAut (FreeGroup (Fin 2))} {τ : Equiv.Perm Sq} (h : O.IsAffineIntertwining φ τ)
    (R : Type*) [CommRing R] :
    (O.boundary1 R).comp (O.affChainMap R φ τ) =
      (Finsupp.lmapDomain R R τ).comp (O.boundary1 R) :=
  Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affChainMap_single, map_smul,
      O.boundary1_schreierChain, ← h.map_freeMonodromyHom, freeMonodromyHom_of, boundary1_single,
      map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, smul_sub, Finsupp.smul_single',
      mul_one]

/-- Every intertwining pair $(\varphi, \tau)$ preserves $1$-cycles $Z_1(O; R)$. -/
theorem IsAffineIntertwining.affChainMap_mem_cycle1 {O : Origami Sq}
    {φ : MulAut (FreeGroup (Fin 2))} {τ : Equiv.Perm Sq} (h : O.IsAffineIntertwining φ τ)
    (R : Type*) [CommRing R] {x : O.Chain1 R} (hx : x ∈ O.Cycle1 R) :
    O.affChainMap R φ τ x ∈ O.Cycle1 R := by
  rw [O.mem_cycle1_iff]
  simpa [(O.mem_cycle1_iff R x).mp hx] using LinearMap.congr_fun (h.boundary1_comp_affChainMap R) x

/-- Bundled Schreier $1$-chain map $\Phi_g : C_1(O; R) \to_R C_1(O; R)$ associated to
$g \in \widetilde{\mathrm{Aff}}(O)$. -/
noncomputable def affLiftChainMap (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) : O.Chain1 R →ₗ[R] O.Chain1 R :=
  O.affChainMap R g.1.1.1 g.1.2

/-- Definitional unfolding of `Origami.affLiftChainMap`. -/
lemma affLiftChainMap_def (O : Origami Sq) (R : Type*) [CommRing R] (g : O.AffineLiftSubgroup) :
    O.affLiftChainMap R g = O.affChainMap R g.1.1.1 g.1.2 := rfl

/-- Evaluation of `O.affLiftChainMap R g` on a single chain generator `Finsupp.single (s, i) r`. -/
@[simp, grind =]
lemma affLiftChainMap_single (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (s : Sq) (i : Fin 2) (r : R) :
    O.affLiftChainMap R g (Finsupp.single (s, i) r) =
      r • O.schreierChain R (g.1.1.1 (FreeGroup.of i)) (g.1.2 s) :=
  O.affChainMap_single R g.1.1.1 g.1.2 s i r

/-- Evaluation of `O.affLiftChainMap R g` on a cellular $1$-chain basis element $e_{s, i}$. -/
@[simp, grind =]
lemma affLiftChainMap_chain1Basis (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (s : Sq) (i : Fin 2) :
    O.affLiftChainMap R g (O.chain1Basis R s i) =
      O.schreierChain R (g.1.1.1 (FreeGroup.of i)) (g.1.2 s) :=
  O.affChainMap_chain1Basis R g.1.1.1 g.1.2 s i

/-- Evaluation of `O.affLiftChainMap R g` on a Fox–Schreier word chain $c_O(w, s)$. -/
theorem affLiftChainMap_schreierChain (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (w : FreeGroup (Fin 2)) (s : Sq) :
    O.affLiftChainMap R g (O.schreierChain R w s) = O.schreierChain R (g.1.1.1 w) (g.1.2 s) :=
  g.2.affChainMap_schreierChain R w s

/-- The identity lift $1 \in \widetilde{\mathrm{Aff}}(O)$ acts as the identity on $C_1(O; R)$. -/
@[simp, grind =]
lemma affLiftChainMap_one (O : Origami Sq) (R : Type*) [CommRing R] :
    O.affLiftChainMap R 1 = LinearMap.id := O.affChainMap_one R

/-- Multiplicativity $\Phi_{g_1 g_2} = \Phi_{g_1} \circ \Phi_{g_2}$ on `O.AffineLiftSubgroup`. -/
theorem affLiftChainMap_mul (O : Origami Sq) (R : Type*) [CommRing R]
    (g₁ g₂ : O.AffineLiftSubgroup) :
    O.affLiftChainMap R (g₁ * g₂) = (O.affLiftChainMap R g₁).comp (O.affLiftChainMap R g₂) :=
  g₁.2.affChainMap_mul g₂.1.1.1 g₂.1.2 R

/-- Every $g \in \widetilde{\mathrm{Aff}}(O)$ preserves cellular $1$-cycles $Z_1(O; R)$. -/
lemma affLiftChainMap_mem_cycle1 (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) {x : O.Chain1 R} (hx : x ∈ O.Cycle1 R) :
    O.affLiftChainMap R g x ∈ O.Cycle1 R := g.2.affChainMap_mem_cycle1 R hx

/-- Equivariance of vertex boundary chains under `O.affLiftChainMap`:
$\Phi_g(\partial_2([v])) = \partial_2([\Psi_O(\pi_{\mathrm{Aff}}(g))(v)])$. -/
theorem affLiftChainMap_vertexBoundaryChain (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (v : O.Vertices) :
    O.affLiftChainMap R g (O.vertexBoundaryChain R v) =
      O.vertexBoundaryChain R (O.affVertexHom (O.affMk g) v) := by
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  set γ := specialAutConjElem g.1.1
  set m := O.vertexRamification (O.vertexMk s)
  have hγ : g.1.1.1 cornerWord = γ * cornerWord * γ⁻¹ := by
    simpa [cornerWordTwo_eq_cornerWord] using specialAutConjElem_spec g.1.1
  have hpow : (γ * cornerWord * γ⁻¹) ^ m = γ * cornerWord ^ m * γ⁻¹ := by
    change (MulAut.conj γ cornerWord) ^ m = MulAut.conj γ (cornerWord ^ m)
    exact (map_pow (MulAut.conj γ) cornerWord m).symm
  let t' : Sq := O.freeMonodromyHom γ⁻¹ (g.1.2 s)
  have hvt' : O.affVertexHom (O.affMk g) (O.vertexMk s) = O.vertexMk t' :=
    O.affVertexHom_affMk_vertexMk g (specialAutConjElem_spec g.1.1) s
  have hm_eq : O.vertexRamification (O.vertexMk t') = m := by
    rw [← hvt', O.vertexRamification_affVertexHom]
  have hfix : O.freeMonodromyHom (cornerWord ^ m) t' = t' := by
    rw [map_pow, O.freeMonodromyHom_cornerWord, ← hm_eq, O.vertexRamification_vertexMk]
    exact O.cornerPerm.pow_minimalPeriod t'
  rw [O.vertexBoundaryChain_vertexMk, O.affLiftChainMap_schreierChain, map_pow, hγ]
  change O.schreierChain R ((γ * cornerWord * γ⁻¹) ^ m) (g.1.2 s) = _
  rw [hpow, O.schreierChain_mul, O.schreierChain_mul, hfix, O.schreierChain_inv, hvt',
    O.vertexBoundaryChain_vertexMk, hm_eq]
  change O.schreierChain R γ t' + O.schreierChain R (cornerWord ^ m) t' +
      -O.schreierChain R γ t' = O.schreierChain R (cornerWord ^ m) t'
  abel

/-- Chain-level boundary equivariance
$\Phi_g \circ \partial_2 = \partial_2 \circ \Psi_O(\pi_{\mathrm{Aff}}(g))_\#$ for
$g \in \widetilde{\mathrm{Aff}}(O)$. -/
theorem affLiftChainMap_comp_boundary2 (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) :
    (O.affLiftChainMap R g).comp (O.boundary2 R) =
      (O.boundary2 R).comp (Finsupp.lmapDomain R R (O.affVertexHom (O.affMk g))) :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp [O.affLiftChainMap_vertexBoundaryChain]

/-- For every $2$-chain $w \in C_2(O; R)$ and $g \in \widetilde{\mathrm{Aff}}(O)$,
$\Phi_g(\partial_2(w))$ lies in $B_1(O; R)$. -/
lemma affLiftChainMap_boundary2_mem (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (w : O.Chain2 R) :
    O.affLiftChainMap R g (O.boundary2 R w) ∈ O.Boundary1 R :=
  ⟨Finsupp.lmapDomain R R (O.affVertexHom (O.affMk g)) w,
    (LinearMap.congr_fun (O.affLiftChainMap_comp_boundary2 R g) w).symm⟩

/-- Every $g \in \widetilde{\mathrm{Aff}}(O)$ preserves cellular $1$-boundaries $B_1(O; R)$. -/
theorem affLiftChainMap_mem_boundary1 (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) {x : O.Chain1 R} (hx : x ∈ O.Boundary1 R) :
    O.affLiftChainMap R g x ∈ O.Boundary1 R := by
  rcases hx with ⟨w, rfl⟩; exact O.affLiftChainMap_boundary2_mem R g w

/-- Induced $R$-linear endomorphism of $H_1(O; R)$ associated to
$g \in \widetilde{\mathrm{Aff}}(O)$. -/
noncomputable def affLiftHomologyEnd (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) : O.Homology1 R →ₗ[R] O.Homology1 R :=
  O.homologyLift R
    ((O.homologyMk R).comp (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O.Cycle1 R)
      ((O.affLiftChainMap R g).comp (O.Cycle1 R).subtype)
      fun z ↦ O.affLiftChainMap_mem_cycle1 R g z.2))
    fun w ↦ (O.homologyMk_eq_zero_iff R _).mpr (O.affLiftChainMap_boundary2_mem R g w)

/-- Definitional unfolding of `Origami.affLiftHomologyEnd`. -/
lemma affLiftHomologyEnd_def (O : Origami Sq) (R : Type*) [CommRing R] (g : O.AffineLiftSubgroup) :
    O.affLiftHomologyEnd R g = O.homologyLift R
      ((O.homologyMk R).comp (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O.Cycle1 R)
        ((O.affLiftChainMap R g).comp (O.Cycle1 R).subtype)
        fun z ↦ O.affLiftChainMap_mem_cycle1 R g z.2))
      fun w ↦ (O.homologyMk_eq_zero_iff R _).mpr (O.affLiftChainMap_boundary2_mem R g w) := rfl

/-- Action of `O.affLiftHomologyEnd R g` on a homology class `[z]`. -/
@[simp, grind =]
lemma affLiftHomologyEnd_homologyMk (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (z : O.Cycle1 R) :
    O.affLiftHomologyEnd R g (O.homologyMk R z) =
      O.homologyMk R ⟨O.affLiftChainMap R g z.1, O.affLiftChainMap_mem_cycle1 R g z.2⟩ := rfl

/-- The identity lift induces the identity endomorphism on $H_1(O; R)$. -/
@[simp, grind =]
lemma affLiftHomologyEnd_one (O : Origami Sq) (R : Type*) [CommRing R] :
    O.affLiftHomologyEnd R 1 = LinearMap.id := O.homology_hom_ext R fun _ ↦ by simp

/-- Multiplicativity of `Origami.affLiftHomologyEnd` under lift composition. -/
lemma affLiftHomologyEnd_mul (O : Origami Sq) (R : Type*) [CommRing R]
    (g₁ g₂ : O.AffineLiftSubgroup) :
    O.affLiftHomologyEnd R (g₁ * g₂) =
      (O.affLiftHomologyEnd R g₁).comp (O.affLiftHomologyEnd R g₂) :=
  O.homology_hom_ext R fun _ ↦ by
    simp only [affLiftHomologyEnd_homologyMk, LinearMap.comp_apply, affLiftChainMap_mul]

/-- Lift-level homological representation
$\widetilde{\mathrm{Aff}}(O) \to^* (H_1(O; R) \simeq_R H_1(O; R))$ induced by
`Origami.affLiftChainMap`. -/
noncomputable def affLiftHomologyRep (O : Origami Sq) (R : Type*) [CommRing R] :
    O.AffineLiftSubgroup →* (O.Homology1 R ≃ₗ[R] O.Homology1 R) where
  toFun g := LinearEquiv.ofLinearMap (O.affLiftHomologyEnd R g) (O.affLiftHomologyEnd R g⁻¹)
    (by rw [← O.affLiftHomologyEnd_mul, mul_inv_cancel, O.affLiftHomologyEnd_one])
    (by rw [← O.affLiftHomologyEnd_mul, inv_mul_cancel, O.affLiftHomologyEnd_one])
  map_one' := LinearEquiv.toLinearMap_injective (O.affLiftHomologyEnd_one R)
  map_mul' g₁ g₂ := LinearEquiv.toLinearMap_injective (O.affLiftHomologyEnd_mul R g₁ g₂)

/-- Definitional unfolding of the underlying linear map of `Origami.affLiftHomologyRep`. -/
lemma affLiftHomologyRep_def (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) :
    (O.affLiftHomologyRep R g).toLinearMap = O.affLiftHomologyEnd R g := rfl

/-- Action of `O.affLiftHomologyRep R g` on a homology class `[z]`. -/
@[simp, grind =]
lemma affLiftHomologyRep_homologyMk (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (z : O.Cycle1 R) :
    O.affLiftHomologyRep R g (O.homologyMk R z) =
      O.homologyMk R ⟨O.affLiftChainMap R g z.1, O.affLiftChainMap_mem_cycle1 R g z.2⟩ := by
  change O.affLiftHomologyEnd R g (O.homologyMk R z) = _; rw [affLiftHomologyEnd_homologyMk]

/-- Chain homotopy formula for inner monodromy automorphisms:
$\Phi_{\iota_O(u)} - \mathrm{id} = H_u \circ \partial_1$ where $H_u([s]) := c_O(u, s)$. -/
theorem affLiftChainMap_innerAffineHom_sub_id (O : Origami Sq) (R : Type*) [CommRing R]
    (u : FreeGroup (Fin 2)) :
    O.affLiftChainMap R (O.innerAffineHom u) - LinearMap.id =
      (Finsupp.linearCombination R fun s ↦ O.schreierChain R u s).comp (O.boundary1 R) := by
  refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
    affLiftChainMap_single, innerAffineHom_fst_coe, innerAffineHom_snd, MulAut.conj_apply,
    boundary1_single, map_sub, Finsupp.linearCombination_single]
  have hinv : O.freeMonodromyHom u⁻¹ (O.freeMonodromyHom u s) = s := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  rw [O.schreierChain_mul, O.schreierChain_mul, O.schreierChain_inv, hinv, O.schreierChain_of,
    freeMonodromyHom_of, smul_add, smul_add, smul_neg, Finsupp.smul_single', mul_one]
  abel

/-- Every inner monodromy lift $\iota_O(u) = (\mathrm{conj}(u), \rho_O(u))$ acts trivially on
$H_1(O; R)$. -/
@[simp, grind =]
theorem affLiftHomologyRep_innerAffineHom (O : Origami Sq) (R : Type*) [CommRing R]
    (u : FreeGroup (Fin 2)) :
    O.affLiftHomologyRep R (O.innerAffineHom u) = 1 := by
  refine LinearEquiv.toLinearMap_injective (O.homology_hom_ext R fun z ↦ ?_)
  change O.affLiftHomologyRep R (O.innerAffineHom u) (O.homologyMk R z) = O.homologyMk R z
  rw [affLiftHomologyRep_homologyMk]; congr 1; ext1
  have hsub := LinearMap.congr_fun (O.affLiftChainMap_innerAffineHom_sub_id R u) z.1
  rwa [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    (O.mem_cycle1_iff R z.1).mp z.2, map_zero, sub_eq_zero] at hsub

/-- Homological representation
$\rho_{O, R}^{\mathrm{hom}} : \mathrm{Aff}(O) \to^* (H_1(O; R) \simeq_R H_1(O; R))$ of the
combinatorial affine group of an origami $O$. -/
noncomputable def affHomologyRep (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Aff →* (O.Homology1 R ≃ₗ[R] O.Homology1 R) :=
  O.affLift (O.affLiftHomologyRep R) (O.affLiftHomologyRep_innerAffineHom R)

/-- Definitional unfolding of `Origami.affHomologyRep`. -/
lemma affHomologyRep_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.affHomologyRep R =
      O.affLift (O.affLiftHomologyRep R) (O.affLiftHomologyRep_innerAffineHom R) := rfl

/-- Evaluation of `O.affHomologyRep R` on a quotient class `O.affMk g`. -/
@[simp, grind =]
lemma affHomologyRep_affMk (O : Origami Sq) (R : Type*) [CommRing R] (g : O.AffineLiftSubgroup) :
    O.affHomologyRep R (O.affMk g) = O.affLiftHomologyRep R g := rfl

/-- Action of `O.affHomologyRep R (O.affMk g)` on a homology class `[z]`. -/
@[grind =]
lemma affHomologyRep_affMk_homologyMk (O : Origami Sq) (R : Type*) [CommRing R]
    (g : O.AffineLiftSubgroup) (z : O.Cycle1 R) :
    O.affHomologyRep R (O.affMk g) (O.homologyMk R z) =
      O.homologyMk R ⟨O.affLiftChainMap R g z.1, O.affLiftChainMap_mem_cycle1 R g z.2⟩ := by
  rw [affHomologyRep_affMk, affLiftHomologyRep_homologyMk]

/-- Left cancellation for `Origami.affHomologyRep` applied to $f^{-1}$ and $f$. -/
@[grind =]
lemma affHomologyRep_inv_apply (O : Origami Sq) (R : Type*) [CommRing R] (f : O.Aff)
    (α : O.Homology1 R) : O.affHomologyRep R f⁻¹ (O.affHomologyRep R f α) = α := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- Right cancellation for `Origami.affHomologyRep` applied to $f$ and $f^{-1}$. -/
@[grind =]
lemma affHomologyRep_apply_inv (O : Origami Sq) (R : Type*) [CommRing R] (f : O.Aff)
    (α : O.Homology1 R) : O.affHomologyRep R f (O.affHomologyRep R f⁻¹ α) = α := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl

/-- On a translation automorphism $\tau \in \mathrm{Aut}(O)$, `O.affHomologyRep R (O.autToAff τ)`
coincides with the covering pushforward along $\tau$. -/
theorem toLinearMap_affHomologyRep_autToAff (O : Origami Sq) (R : Type*) [CommRing R]
    (τ : O.autSubgroup) :
    (O.affHomologyRep R (O.autToAff τ)).toLinearMap =
      ((O.isTranslationAut_def τ.1 ▸
        (O.mem_autSubgroup_iff τ.1).mp τ.2)).homologyPushforward R := by
  refine O.homology_hom_ext R fun z ↦ ?_
  rw [O.autToAff_def, LinearEquiv.coe_coe, affHomologyRep_affMk_homologyMk,
    IsCovering.homologyPushforward_homologyMk]
  congr 1; ext1
  have hchain : O.affChainMap R 1 τ.1 = O.chain1Pushforward O τ.1 R :=
    Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by simp
  exact LinearMap.congr_fun hchain z.1

end HomologicalRepresentation

/-! ### 2. Holonomy Equivariance, Covering Equivariance, and Invariant Holonomy Submodules -/

section EquivarianceAndHolonomy

/-- For every word $w \in F_2$ and square $s \in \mathrm{Sq}$, the chain holonomy of
`O.schreierChain R w s` equals the cast of `FreeGroup.expVecTwo w`. -/
theorem chain1Holonomy_schreierChain {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) (i : Fin 2) :
    O.chain1Holonomy R (O.schreierChain R w s) i = algebraMap ℤ R (FreeGroup.expVecTwo w i) := by
  induction w using FreeGroup.induction_on generalizing s with
  | one => simp
  | of j =>
    rw [O.schreierChain_of, O.chain1Holonomy_single, FreeGroup.expVecTwo_of_apply]
    split_ifs <;> simp
  | inv_of j _ =>
    rw [O.schreierChain_inv, map_neg, Pi.neg_apply, O.schreierChain_of, O.chain1Holonomy_single,
      FreeGroup.expVecTwo_inv_apply, FreeGroup.expVecTwo_of_apply, map_neg]
    split_ifs <;> simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O.schreierChain_mul, map_add, Pi.add_apply, ih₁, ih₂, FreeGroup.expVecTwo_mul_apply,
      map_add]

/-- **Holonomy equivariance**: for every $f \in \mathrm{Aff}(O)$ and $\alpha \in H_1(O; R)$,
$\mathrm{hol}_O(\rho_{O, R}^{\mathrm{hom}}(f)(\alpha)) = D_O(f) \cdot \mathrm{hol}_O(\alpha)$. -/
theorem holonomyMap_affHomologyRep {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (f : O.Aff) (α : O.Homology1 R) :
    O.holonomyMap R (O.affHomologyRep R f α) =
      ((O.affDerivative f : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ R)).mulVec
        (O.holonomyMap R α) := by
  induction f using aff_induction_on with | hm g =>
  obtain ⟨z, rfl⟩ := O.surjective_homologyMk R α
  rw [affHomologyRep_affMk_homologyMk, holonomyMap_homologyMk, holonomyMap_homologyMk,
    affDerivative_affMk, FreeGroup.coe_specialAutTwoToSL]
  let M : Matrix (Fin 2) (Fin 2) R := (FreeGroup.abMatrixTwo g.1.1.1).map (algebraMap ℤ R)
  have hlin : (O.chain1Holonomy R).comp (O.affLiftChainMap R g) =
      (Matrix.mulVecLin M).comp (O.chain1Holonomy R) := by
    refine Finsupp.lhom_ext' fun ⟨s, k⟩ ↦ LinearMap.ext fun r ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affLiftChainMap_single, map_smul,
      Pi.smul_apply, O.chain1Holonomy_schreierChain, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.map_apply,
      FreeGroup.abMatrixTwo_apply, O.chain1Holonomy_single]
    fin_cases k <;> simp [mul_comm]
  exact LinearMap.congr_fun hlin z.1

/-- Membership in `O.zeroHolonomySubmodule R` is invariant under `O.affHomologyRep R f`. -/
@[grind =]
theorem affHomologyRep_mem_zeroHolonomySubmodule_iff {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (f : O.Aff) (α : O.Homology1 R) :
    O.affHomologyRep R f α ∈ O.zeroHolonomySubmodule R ↔ α ∈ O.zeroHolonomySubmodule R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_zeroHolonomySubmodule_iff] at h ⊢
    have hinv := O.holonomyMap_affHomologyRep R f⁻¹ (O.affHomologyRep R f α)
    rwa [O.affHomologyRep_inv_apply, h, Matrix.mulVec_zero] at hinv
  · rw [mem_zeroHolonomySubmodule_iff] at h ⊢
    rw [O.holonomyMap_affHomologyRep, h, Matrix.mulVec_zero]

/-- `O.zeroHolonomySubmodule R` is invariant under `O.affHomologyRep R f` for every
$f \in \mathrm{Aff}(O)$. -/
@[simp, grind =]
theorem map_affHomologyRep_zeroHolonomySubmodule {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (f : O.Aff) :
    (O.zeroHolonomySubmodule R).map (O.affHomologyRep R f).toLinearMap =
      O.zeroHolonomySubmodule R := by
  ext β; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨α, hα, hαβ⟩ ↦ hαβ ▸ (O.affHomologyRep_mem_zeroHolonomySubmodule_iff R f α).mpr hα,
    fun hβ ↦ ⟨O.affHomologyRep R f⁻¹ β,
      (O.affHomologyRep_mem_zeroHolonomySubmodule_iff R f⁻¹ β).mpr hβ,
      O.affHomologyRep_apply_inv R f β⟩⟩

/-- **Covering pushforward equivariance**: if $f_1 \in \mathrm{Aff}(O_1)$ descends along an
origami covering $p : O_1 \to O_2$ to $f_2 \in \mathrm{Aff}(O_2)$, then
$\rho_{O_2, R}^{\mathrm{hom}}(f_2)(p_*(\alpha)) = p_*(\rho_{O_1, R}^{\mathrm{hom}}(f_1)(\alpha))$.
-/
theorem AffDescendsAlong.affHomologyRep_homologyPushforward {Sq₁ Sq₂ : Type*}
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂)
    (R : Type*) [CommRing R] (α : O₁.Homology1 R) :
    O₂.affHomologyRep R f₂ (hp.homologyPushforward R α) =
      hp.homologyPushforward R (O₁.affHomologyRep R f₁ α) := by
  rcases hd with ⟨g₁, g₂, rfl, rfl, hφ, hsemi⟩
  obtain ⟨z, rfl⟩ := O₁.surjective_homologyMk R α
  simp only [IsCovering.homologyPushforward_homologyMk, affHomologyRep_affMk_homologyMk]
  congr 1; ext1
  have hφ_val : g₁.1.1.1 = g₂.1.1.1 := congrArg Subtype.val hφ
  have hchain : (O₂.affLiftChainMap R g₂).comp (O₁.chain1Pushforward O₂ p R) =
      (O₁.chain1Pushforward O₂ p R).comp (O₁.affLiftChainMap R g₁) :=
    Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by
      simp [← hφ_val, ← hsemi, hp.chain1Pushforward_schreierChain]
  exact LinearMap.congr_fun hchain z.1

/-- Operator-level pushforward equivariance
$\rho_{O_2, R}^{\mathrm{hom}}(f_2) \circ p_* = p_* \circ \rho_{O_1, R}^{\mathrm{hom}}(f_1)$. -/
theorem AffDescendsAlong.affHomologyRep_comp_homologyPushforward {Sq₁ Sq₂ : Type*}
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) (R : Type*) [CommRing R] :
    (O₂.affHomologyRep R f₂).toLinearMap.comp (hp.homologyPushforward R) =
      (hp.homologyPushforward R).comp (O₁.affHomologyRep R f₁).toLinearMap :=
  LinearMap.ext (hd.affHomologyRep_homologyPushforward hp R)

private lemma sum_univ_filter_perm {Sq₁ Sq₂ M : Type*} [Fintype Sq₁] [DecidableEq Sq₂]
    [AddCommMonoid M] {p : Sq₁ → Sq₂} {σ₁ : Equiv.Perm Sq₁} {σ₂ : Equiv.Perm Sq₂}
    (hsemi : ∀ s₁ : Sq₁, p (σ₁ s₁) = σ₂ (p s₁)) (s₂ : Sq₂) (k : Sq₁ → M) :
    ∑ t₁ ∈ Finset.univ.filter (fun t₁ : Sq₁ ↦ p t₁ = σ₂ s₂), k t₁ =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ : Sq₁ ↦ p s₁ = s₂), k (σ₁ s₁) := by
  refine (Finset.sum_bij (fun s₁ _ ↦ σ₁ s₁) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro s₁ hs₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ ⊢; rw [hsemi, hs₁]
  · intro _ _ _ _ h; exact σ₁.injective h
  · intro t₁ ht₁
    refine ⟨σ₁.symm t₁, ?_, σ₁.apply_symm_apply t₁⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ⊢
    exact σ₂.injective (by rw [← hsemi, σ₁.apply_symm_apply, ht₁])

private lemma IsCovering.chain1Pullback_schreierChain {Sq₁ Sq₂ : Type*} [Fintype Sq₁]
    [DecidableEq Sq₂] {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (w : FreeGroup (Fin 2)) (s₂ : Sq₂) :
    O₁.chain1Pullback O₂ p R (O₂.schreierChain R w s₂) =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ : Sq₁ ↦ p s₁ = s₂), O₁.schreierChain R w s₁ := by
  classical
  have hsingle : ∀ (i : Fin 2) (t₂ : Sq₂),
      O₁.chain1Pullback O₂ p R (Finsupp.single (t₂, i) 1) =
        ∑ s₁ ∈ Finset.univ.filter (fun s₁ : Sq₁ ↦ p s₁ = t₂), Finsupp.single (s₁, i) 1 := by
    intro i t₂; ext ⟨u₁, j⟩; rw [O₁.chain1Pullback_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp only [and_true]
      by_cases hpu : p u₁ = t₂
      · subst hpu; simp [Finset.sum_ite_eq']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hpu)]
        exact (Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hbu ↦
          absurd (hbu ▸ (Finset.mem_filter.mp hb).2) hpu).symm
    · simp [hij]
  induction w using FreeGroup.induction_on generalizing s₂ with
  | one => simp
  | of i =>
    rw [O₂.schreierChain_of, hsingle]
    exact Finset.sum_congr rfl fun s₁ _ ↦ (O₁.schreierChain_of R i s₁).symm
  | inv_of i _ =>
    rw [O₂.schreierChain_inv, map_neg, O₂.schreierChain_of, hsingle,
      sum_univ_filter_perm (hp.map_freeMonodromyHom (FreeGroup.of i)⁻¹), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by rw [O₁.schreierChain_inv, O₁.schreierChain_of]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O₂.schreierChain_mul, map_add, ih₁, ih₂,
      sum_univ_filter_perm (hp.map_freeMonodromyHom w₂), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s₁ _ ↦ (O₁.schreierChain_mul R w₁ w₂ s₁).symm

/-- **Covering pullback equivariance**: when `Sq₁` is finite, if $f_1 \in \mathrm{Aff}(O_1)$
descends along an origami covering $p : O_1 \to O_2$ to $f_2 \in \mathrm{Aff}(O_2)$, then
$\rho_{O_1, R}^{\mathrm{hom}}(f_1)(p^*(\beta)) = p^*(\rho_{O_2, R}^{\mathrm{hom}}(f_2)(\beta))$.
-/
theorem AffDescendsAlong.affHomologyRep_homologyPullback {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂)
    (R : Type*) [CommRing R] (β : O₂.Homology1 R) :
    O₁.affHomologyRep R f₁ (hp.homologyPullback R β) =
      hp.homologyPullback R (O₂.affHomologyRep R f₂ β) := by
  cases nonempty_fintype Sq₁; classical
  rcases hd with ⟨g₁, g₂, rfl, rfl, hφ, hsemi⟩
  obtain ⟨z, rfl⟩ := O₂.surjective_homologyMk R β
  simp only [IsCovering.homologyPullback_homologyMk, affHomologyRep_affMk_homologyMk]
  congr 1; ext1
  have hφ_val : g₁.1.1.1 = g₂.1.1.1 := congrArg Subtype.val hφ
  have hchain : (O₁.affLiftChainMap R g₁).comp (O₁.chain1Pullback O₂ p R) =
      (O₁.chain1Pullback O₂ p R).comp (O₂.affLiftChainMap R g₂) := by
    refine Finsupp.lhom_ext' fun ⟨s₂, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    change O₁.affLiftChainMap R g₁ (O₁.chain1Pullback O₂ p R (Finsupp.single (s₂, i) r)) =
      O₁.chain1Pullback O₂ p R (O₂.affLiftChainMap R g₂ (Finsupp.single (s₂, i) r))
    have hs : O₁.chain1Pullback O₂ p R (Finsupp.single (s₂, i) r) =
        r • O₁.chain1Pullback O₂ p R (O₂.schreierChain R (FreeGroup.of i) s₂) := by
      rw [O₂.schreierChain_of, ← map_smul, Finsupp.smul_single', mul_one]
    rw [hs, map_smul, hp.chain1Pullback_schreierChain, map_sum, affLiftChainMap_single, map_smul,
      hp.chain1Pullback_schreierChain, sum_univ_filter_perm hsemi]
    congr 1; exact Finset.sum_congr rfl fun s₁ _ ↦ by
      rw [O₁.schreierChain_of, affLiftChainMap_single, one_smul, hφ_val]
  exact LinearMap.congr_fun hchain z.1

/-- Operator-level pullback equivariance
$\rho_{O_1, R}^{\mathrm{hom}}(f_1) \circ p^* = p^* \circ \rho_{O_2, R}^{\mathrm{hom}}(f_2)$ when
`Sq₁` is finite. -/
theorem AffDescendsAlong.affHomologyRep_comp_homologyPullback {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) (R : Type*) [CommRing R] :
    (O₁.affHomologyRep R f₁).toLinearMap.comp (hp.homologyPullback R) =
      (hp.homologyPullback R).comp (O₂.affHomologyRep R f₂).toLinearMap :=
  LinearMap.ext (hd.affHomologyRep_homologyPullback hp R)

/-- Covering pushforward preserves torus holonomy: $\mathrm{hol}_{O_2}(p_*(\alpha)) =
\mathrm{hol}_{O_1}(\alpha)$ for any origami covering $p : O_1 \to O_2$. -/
@[simp, grind =]
theorem IsCovering.holonomyMap_homologyPushforward {Sq₁ Sq₂ : Type*}
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (α : O₁.Homology1 R) :
    O₂.holonomyMap R (hp.homologyPushforward R α) = O₁.holonomyMap R α := by
  have hcov_eq : (isCovering_unitProjection O₂).comp hp = isCovering_unitProjection O₁ := rfl
  have hcomp := (isCovering_unitProjection O₂).homologyPushforward_comp hp R
  rw [O₂.holonomyMap_eq_trivialEquiv_comp_pushforward,
    O₁.holonomyMap_eq_trivialEquiv_comp_pushforward, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1; exact (LinearMap.congr_fun (hcov_eq ▸ hcomp) α).symm

/-- Membership in `O.stdHolonomySubmodule R` is invariant under `O.affHomologyRep R f` on any
finite origami $O$. -/
@[grind =]
theorem affHomologyRep_mem_stdHolonomySubmodule_iff {Sq : Type*} [Finite Sq] (O : Origami Sq)
    (R : Type*) [CommRing R] (f : O.Aff) (α : O.Homology1 R) :
    O.affHomologyRep R f α ∈ O.stdHolonomySubmodule R ↔ α ∈ O.stdHolonomySubmodule R := by
  have step : ∀ (f' : O.Aff) {γ : O.Homology1 R},
      γ ∈ O.stdHolonomySubmodule R → O.affHomologyRep R f' γ ∈ O.stdHolonomySubmodule R := by
    rintro f' _ ⟨β, rfl⟩
    obtain ⟨h, hd, -⟩ := existsUnique_affDescendsAlong_trivial (isCovering_unitProjection O) f'
    rw [hd.affHomologyRep_homologyPullback (isCovering_unitProjection O) R β]
    exact ⟨trivial.affHomologyRep R h β, rfl⟩
  exact ⟨fun h ↦ O.affHomologyRep_inv_apply R f α ▸ step f⁻¹ h, step f⟩

/-- `O.stdHolonomySubmodule R` is invariant under `O.affHomologyRep R f` for every
$f \in \mathrm{Aff}(O)$ on a finite origami $O$. -/
@[simp, grind =]
theorem map_affHomologyRep_stdHolonomySubmodule {Sq : Type*} [Finite Sq] (O : Origami Sq)
    (R : Type*) [CommRing R] (f : O.Aff) :
    (O.stdHolonomySubmodule R).map (O.affHomologyRep R f).toLinearMap =
      O.stdHolonomySubmodule R := by
  ext β; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨α, hα, hαβ⟩ ↦ hαβ ▸ (O.affHomologyRep_mem_stdHolonomySubmodule_iff R f α).mpr hα,
    fun hβ ↦ ⟨O.affHomologyRep R f⁻¹ β,
      (O.affHomologyRep_mem_stdHolonomySubmodule_iff R f⁻¹ β).mpr hβ,
      O.affHomologyRep_apply_inv R f β⟩⟩

end EquivarianceAndHolonomy

/-! ### 3. Symplecticity of the Homological Representation -/

section Symplecticity

private lemma apply_eq_iff_eq_inv {Sq : Type*} (σ : Equiv.Perm Sq) (s u : Sq) :
    σ s = u ↔ s = σ⁻¹ u :=
  ⟨fun h ↦ h ▸ (σ.symm_apply_apply s).symm, fun h ↦ h ▸ σ.apply_symm_apply u⟩

private def twistOrigami {Sq : Type*} (O : Origami Sq) (φ : MulAut (FreeGroup (Fin 2))) :
    Origami Sq :=
  ⟨O.freeMonodromyHom (φ (FreeGroup.of 0)), O.freeMonodromyHom (φ (FreeGroup.of 1))⟩

private lemma twistOrigami_freeMonodromyHom {Sq : Type*} (O : Origami Sq)
    (φ : MulAut (FreeGroup (Fin 2))) :
    (twistOrigami O φ).freeMonodromyHom = O.freeMonodromyHom.comp φ.toMonoidHom :=
  FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp [twistOrigami]

private lemma twistOrigami_one {Sq : Type*} (O : Origami Sq) : twistOrigami O 1 = O := by
  ext <;> simp [twistOrigami]

private lemma twistOrigami_mul {Sq : Type*} (O : Origami Sq)
    (φ₁ φ₂ : MulAut (FreeGroup (Fin 2))) :
    twistOrigami (twistOrigami O φ₁) φ₂ = twistOrigami O (φ₁ * φ₂) := by
  have h0 := congrArg (fun f : FreeGroup (Fin 2) →* Equiv.Perm Sq ↦ f (φ₂ (FreeGroup.of 0)))
    (twistOrigami_freeMonodromyHom O φ₁)
  have h1 := congrArg (fun f : FreeGroup (Fin 2) →* Equiv.Perm Sq ↦ f (φ₂ (FreeGroup.of 1)))
    (twistOrigami_freeMonodromyHom O φ₁)
  ext s; exacts [Equiv.Perm.ext_iff.mp h0 s, Equiv.Perm.ext_iff.mp h1 s]

private lemma twistChainMap_schreierChain {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) (w : FreeGroup (Fin 2)) (s : Sq) :
    O.affChainMap R φ 1 ((twistOrigami O φ).schreierChain R w s) = O.schreierChain R (φ w) s := by
  induction w using FreeGroup.induction_on generalizing s with
  | one => simp
  | of i => rw [(twistOrigami O φ).schreierChain_of, affChainMap_single, one_smul]; rfl
  | inv_of i _ =>
    rw [(twistOrigami O φ).schreierChain_inv, map_neg, (twistOrigami O φ).schreierChain_of,
      affChainMap_single, one_smul, Equiv.Perm.one_apply, twistOrigami_freeMonodromyHom,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, O.schreierChain_inv, map_inv]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [(twistOrigami O φ).schreierChain_mul, map_add, ih₁, ih₂, twistOrigami_freeMonodromyHom,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, O.schreierChain_mul]

private lemma twistChainMap_comp {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (φ₁ φ₂ : MulAut (FreeGroup (Fin 2))) :
    (O.affChainMap R φ₁ 1).comp ((twistOrigami O φ₁).affChainMap R φ₂ 1) =
      O.affChainMap R (φ₁ * φ₂) 1 :=
  Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by
    simp [MulAut.mul_apply, twistChainMap_schreierChain]

private lemma boundary1_comp_twistChainMap {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) :
    (O.boundary1 R).comp (O.affChainMap R φ 1) = (twistOrigami O φ).boundary1 R :=
  Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
    fin_cases i <;> simp [O.boundary1_schreierChain, twistOrigami, smul_sub]

private lemma twistChainMap_mem_cycle1 {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin 2))) {x : (Sq × Fin 2) →₀ R}
    (hx : x ∈ (twistOrigami O φ).Cycle1 R) :
    O.affChainMap R φ 1 x ∈ O.Cycle1 R := by
  rw [O.mem_cycle1_iff, ← LinearMap.comp_apply, boundary1_comp_twistChainMap]
  exact ((twistOrigami O φ).mem_cycle1_iff R x).mp hx

private lemma twistChainMap_cpAutA_apply {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (y : (Sq × Fin 2) →₀ R) (u : Sq) :
    O.affChainMap R FreeGroup.cpAutA 1 y (u, 0) = y (O.σb⁻¹ u, 0) ∧
      O.affChainMap R FreeGroup.cpAutA 1 y (u, 1) = y (u, 0) + y (u, 1) := by
  classical
  have h0 : (Finsupp.lapply (R := R) (u, 0)).comp (O.affChainMap R FreeGroup.cpAutA 1) =
      Finsupp.lapply (R := R) (O.σb⁻¹ u, 0) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply, apply_eq_iff_eq_inv]
  have h1 : (Finsupp.lapply (R := R) (u, 1)).comp (O.affChainMap R FreeGroup.cpAutA 1) =
      Finsupp.lapply (R := R) (u, 0) + Finsupp.lapply (R := R) (u, 1) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply]
  exact ⟨LinearMap.congr_fun h0 y, LinearMap.congr_fun h1 y⟩

private lemma chainIntersectionPairing_twist_cpAutA {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (x : (Sq × Fin 2) →₀ R) {y : (Sq × Fin 2) →₀ R}
    (hy : y ∈ (twistOrigami O FreeGroup.cpAutA).Cycle1 R) :
    O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutA 1 x)
        (O.affChainMap R FreeGroup.cpAutA 1 y) =
      (twistOrigami O FreeGroup.cpAutA).chainIntersectionPairing R x y := by
  let O' := twistOrigami O FreeGroup.cpAutA
  have hO'a : O'.σa = O.σa * O.σb := by simp [O', twistOrigami]
  have hO'b : O'.σb = O.σb := by simp [O', twistOrigami]
  have hlin : (O.chainIntersectionPairing R).flip (O.affChainMap R FreeGroup.cpAutA 1 y) ∘ₗ
      O.affChainMap R FreeGroup.cpAutA 1 = (O'.chainIntersectionPairing R).flip y := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change O.chainIntersectionPairing R
          (O.affChainMap R FreeGroup.cpAutA 1 (Finsupp.single (s, 0) r))
          (O.affChainMap R FreeGroup.cpAutA 1 y) =
        O'.chainIntersectionPairing R (Finsupp.single (s, 0) r) y
      rw [affChainMap_single, FreeGroup.cpAutA_of_zero, Equiv.Perm.one_apply, O.schreierChain_mul,
        freeMonodromyHom_of_one, O.schreierChain_of, O.schreierChain_of, smul_add,
        Finsupp.smul_single', Finsupp.smul_single', mul_one, map_add, LinearMap.add_apply,
        O.chainIntersectionPairing_single_zero, O.chainIntersectionPairing_single_one,
        O'.chainIntersectionPairing_single_zero, hO'b, show O.σb⁻¹ (O.σb s) = s from
          O.σb.symm_apply_apply s,
        (twistChainMap_cpAutA_apply O R y s).2, (twistChainMap_cpAutA_apply O R y (O.σa⁻¹ s)).1]
      have hcy : O'.boundary1 R y s = 0 := by rw [(O'.mem_cycle1_iff R y).mp hy]; rfl
      rw [O'.boundary1_apply, hO'a, hO'b, mul_inv_rev, Equiv.Perm.mul_apply] at hcy
      change r * (y (s, 0) + y (s, 1)) + -(r * y (O.σb⁻¹ (O.σa⁻¹ s), 0)) = r * y (O.σb⁻¹ s, 1)
      rw [show r * (y (s, 0) + y (s, 1)) + -(r * y (O.σb⁻¹ (O.σa⁻¹ s), 0)) =
        r * y (O.σb⁻¹ s, 1) -
          r * (y (O.σb⁻¹ (O.σa⁻¹ s), 0) - y (s, 0) + y (O.σb⁻¹ s, 1) - y (s, 1)) by ring,
        hcy, mul_zero, sub_zero]
    · change O.chainIntersectionPairing R
          (O.affChainMap R FreeGroup.cpAutA 1 (Finsupp.single (s, 1) r))
          (O.affChainMap R FreeGroup.cpAutA 1 y) =
        O'.chainIntersectionPairing R (Finsupp.single (s, 1) r) y
      rw [affChainMap_single, FreeGroup.cpAutA_of_one, Equiv.Perm.one_apply, O.schreierChain_of,
        Finsupp.smul_single', mul_one, O.chainIntersectionPairing_single_one,
        O'.chainIntersectionPairing_single_one, hO'a, mul_inv_rev, Equiv.Perm.mul_apply,
        (twistChainMap_cpAutA_apply O R y (O.σa⁻¹ s)).1]
  exact LinearMap.congr_fun hlin x

private lemma twistChainMap_cpAutBSymm_apply {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (y : (Sq × Fin 2) →₀ R) (u : Sq) :
    O.affChainMap R FreeGroup.cpAutB.symm 1 y (u, 0) = y (u, 0) + y (u, 1) ∧
      O.affChainMap R FreeGroup.cpAutB.symm 1 y (u, 1) = y (O.σa⁻¹ u, 1) := by
  classical
  have h0 : (Finsupp.lapply (R := R) (u, 0)).comp (O.affChainMap R FreeGroup.cpAutB.symm 1) =
      Finsupp.lapply (R := R) (u, 0) + Finsupp.lapply (R := R) (u, 1) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply]
  have h1 : (Finsupp.lapply (R := R) (u, 1)).comp (O.affChainMap R FreeGroup.cpAutB.symm 1) =
      Finsupp.lapply (R := R) (O.σa⁻¹ u, 1) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply, apply_eq_iff_eq_inv]
  exact ⟨LinearMap.congr_fun h0 y, LinearMap.congr_fun h1 y⟩

private lemma chainIntersectionPairing_twist_cpAutBSymm {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (x : (Sq × Fin 2) →₀ R) {y : (Sq × Fin 2) →₀ R}
    (hy : y ∈ (twistOrigami O FreeGroup.cpAutB.symm).Cycle1 R) :
    O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutB.symm 1 x)
        (O.affChainMap R FreeGroup.cpAutB.symm 1 y) =
      (twistOrigami O FreeGroup.cpAutB.symm).chainIntersectionPairing R x y := by
  let O' := twistOrigami O FreeGroup.cpAutB.symm
  have hO'a : O'.σa = O.σa := by simp [O', twistOrigami]
  have hO'b : O'.σb = O.σb * O.σa := by simp [O', twistOrigami]
  have hlin : (O.chainIntersectionPairing R).flip (O.affChainMap R FreeGroup.cpAutB.symm 1 y) ∘ₗ
      O.affChainMap R FreeGroup.cpAutB.symm 1 = (O'.chainIntersectionPairing R).flip y := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change O.chainIntersectionPairing R
          (O.affChainMap R FreeGroup.cpAutB.symm 1 (Finsupp.single (s, 0) r))
          (O.affChainMap R FreeGroup.cpAutB.symm 1 y) =
        O'.chainIntersectionPairing R (Finsupp.single (s, 0) r) y
      rw [affChainMap_single, FreeGroup.cpAutB_symm_of_zero, Equiv.Perm.one_apply,
        O.schreierChain_of, Finsupp.smul_single', mul_one, O.chainIntersectionPairing_single_zero,
        O'.chainIntersectionPairing_single_zero, hO'b, mul_inv_rev, Equiv.Perm.mul_apply,
        (twistChainMap_cpAutBSymm_apply O R y (O.σb⁻¹ s)).2]
    · change O.chainIntersectionPairing R
          (O.affChainMap R FreeGroup.cpAutB.symm 1 (Finsupp.single (s, 1) r))
          (O.affChainMap R FreeGroup.cpAutB.symm 1 y) =
        O'.chainIntersectionPairing R (Finsupp.single (s, 1) r) y
      rw [affChainMap_single, FreeGroup.cpAutB_symm_of_one, Equiv.Perm.one_apply,
        O.schreierChain_mul, freeMonodromyHom_of_zero, O.schreierChain_of, O.schreierChain_of,
        smul_add, Finsupp.smul_single', Finsupp.smul_single', mul_one, map_add,
        LinearMap.add_apply, O.chainIntersectionPairing_single_one,
        O.chainIntersectionPairing_single_zero, O'.chainIntersectionPairing_single_one, hO'a,
        show O.σa⁻¹ (O.σa s) = s from O.σa.symm_apply_apply s,
        (twistChainMap_cpAutBSymm_apply O R y s).1,
        (twistChainMap_cpAutBSymm_apply O R y (O.σb⁻¹ s)).2]
      have hcy : O'.boundary1 R y s = 0 := by rw [(O'.mem_cycle1_iff R y).mp hy]; rfl
      rw [O'.boundary1_apply, hO'a, hO'b, mul_inv_rev, Equiv.Perm.mul_apply] at hcy
      change -(r * (y (s, 0) + y (s, 1))) + r * y (O.σa⁻¹ (O.σb⁻¹ s), 1) = -(r * y (O.σa⁻¹ s, 0))
      rw [show -(r * (y (s, 0) + y (s, 1))) + r * y (O.σa⁻¹ (O.σb⁻¹ s), 1) =
        -(r * y (O.σa⁻¹ s, 0)) +
          r * (y (O.σa⁻¹ s, 0) - y (s, 0) + y (O.σa⁻¹ (O.σb⁻¹ s), 1) - y (s, 1)) by ring,
        hcy, mul_zero, add_zero]
  exact LinearMap.congr_fun hlin x

private lemma twistChainMap_cpAutC_apply {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (x : (Sq × Fin 2) →₀ R) (u : Sq) :
    O.affChainMap R FreeGroup.cpAutC 1 x (u, 0) = x (u, 0) ∧
      O.affChainMap R FreeGroup.cpAutC 1 x (u, 1) = x (O.σa⁻¹ u, 0) + x (u, 1) := by
  classical
  have h0 : (Finsupp.lapply (R := R) (u, 0)).comp (O.affChainMap R FreeGroup.cpAutC 1) =
      Finsupp.lapply (R := R) (u, 0) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply]
  have h1 : (Finsupp.lapply (R := R) (u, 1)).comp (O.affChainMap R FreeGroup.cpAutC 1) =
      Finsupp.lapply (R := R) (O.σa⁻¹ u, 0) + Finsupp.lapply (R := R) (u, 1) :=
    Finsupp.lhom_ext' fun ⟨_, i⟩ ↦ LinearMap.ext fun _ ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [O.schreierChain_mul, Finsupp.single_apply, apply_eq_iff_eq_inv]
  exact ⟨LinearMap.congr_fun h0 x, LinearMap.congr_fun h1 x⟩

private lemma chainIntersectionPairing_twist_cpAutC {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] {x : (Sq × Fin 2) →₀ R}
    (hx : x ∈ (twistOrigami O FreeGroup.cpAutC).Cycle1 R) (y : (Sq × Fin 2) →₀ R) :
    O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutC 1 x)
        (O.affChainMap R FreeGroup.cpAutC 1 y) =
      (twistOrigami O FreeGroup.cpAutC).chainIntersectionPairing R x y := by
  let O' := twistOrigami O FreeGroup.cpAutC
  have hO'a : O'.σa = O.σb * O.σa := by simp [O', twistOrigami]
  have hO'b : O'.σb = O.σb := by simp [O', twistOrigami]
  have hlin : (O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutC 1 x)).comp
      (O.affChainMap R FreeGroup.cpAutC 1) = O'.chainIntersectionPairing R x := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutC 1 x)
          (O.affChainMap R FreeGroup.cpAutC 1 (Finsupp.single (s, 0) r)) =
        O'.chainIntersectionPairing R x (Finsupp.single (s, 0) r)
      have hainv : O.σa⁻¹ (O.σa s) = s := O.σa.symm_apply_apply s
      have hbinv : O.σb⁻¹ (O.σb (O.σa s)) = O.σa s := O.σb.symm_apply_apply (O.σa s)
      rw [affChainMap_single, FreeGroup.cpAutC_of_zero, Equiv.Perm.one_apply, O.schreierChain_mul,
        freeMonodromyHom_of_zero, O.schreierChain_of, O.schreierChain_of, smul_add,
        Finsupp.smul_single', Finsupp.smul_single', mul_one, map_add,
        O.chainIntersectionPairing_right_single_one, O.chainIntersectionPairing_right_single_zero,
        O'.chainIntersectionPairing_right_single_zero, hO'a, Equiv.Perm.mul_apply,
        (twistChainMap_cpAutC_apply O R x (O.σb (O.σa s))).1,
        (twistChainMap_cpAutC_apply O R x (O.σa s)).2, hainv]
      have hcx : O'.boundary1 R x (O.σb (O.σa s)) = 0 := by
        rw [(O'.mem_cycle1_iff R x).mp hx]; rfl
      rw [O'.boundary1_apply, hO'a, hO'b, mul_inv_rev, Equiv.Perm.mul_apply, hbinv, hainv] at hcx
      rw [show x (O.σb (O.σa s), 0) * r + -((x (s, 0) + x (O.σa s, 1)) * r) =
        -(x (O.σb (O.σa s), 1) * r) -
          (x (s, 0) - x (O.σb (O.σa s), 0) + x (O.σa s, 1) - x (O.σb (O.σa s), 1)) * r by ring,
        hcx, zero_mul, sub_zero]
    · change O.chainIntersectionPairing R (O.affChainMap R FreeGroup.cpAutC 1 x)
          (O.affChainMap R FreeGroup.cpAutC 1 (Finsupp.single (s, 1) r)) =
        O'.chainIntersectionPairing R x (Finsupp.single (s, 1) r)
      rw [affChainMap_single, FreeGroup.cpAutC_of_one, Equiv.Perm.one_apply, O.schreierChain_of,
        Finsupp.smul_single', mul_one, O.chainIntersectionPairing_right_single_one,
        O'.chainIntersectionPairing_right_single_one, hO'b,
        (twistChainMap_cpAutC_apply O R x (O.σb s)).1]
  exact LinearMap.congr_fun hlin y

private lemma chainIntersectionPairing_twist_inv_step (Sq : Type*) (R : Type*) [CommRing R]
    (ψ : MulAut (FreeGroup (Fin 2)))
    (ih : ∀ (O₀ : Origami Sq) {u v : (Sq × Fin 2) →₀ R},
      u ∈ (twistOrigami O₀ ψ).Cycle1 R → v ∈ (twistOrigami O₀ ψ).Cycle1 R →
      O₀.chainIntersectionPairing R (O₀.affChainMap R ψ 1 u) (O₀.affChainMap R ψ 1 v) =
        (twistOrigami O₀ ψ).chainIntersectionPairing R u v) :
    ∀ (O₀ : Origami Sq) {u v : (Sq × Fin 2) →₀ R},
      u ∈ (twistOrigami O₀ ψ⁻¹).Cycle1 R → v ∈ (twistOrigami O₀ ψ⁻¹).Cycle1 R →
      O₀.chainIntersectionPairing R (O₀.affChainMap R ψ⁻¹ 1 u) (O₀.affChainMap R ψ⁻¹ 1 v) =
        (twistOrigami O₀ ψ⁻¹).chainIntersectionPairing R u v := by
  intro O₀ u v hu hv
  let O' := twistOrigami O₀ ψ⁻¹
  have hOO' : twistOrigami O' ψ = O₀ := by rw [twistOrigami_mul, inv_mul_cancel, twistOrigami_one]
  have hu' : O₀.affChainMap R ψ⁻¹ 1 u ∈ (twistOrigami O' ψ).Cycle1 R :=
    hOO'.symm ▸ twistChainMap_mem_cycle1 O₀ R ψ⁻¹ hu
  have hv' : O₀.affChainMap R ψ⁻¹ 1 v ∈ (twistOrigami O' ψ).Cycle1 R :=
    hOO'.symm ▸ twistChainMap_mem_cycle1 O₀ R ψ⁻¹ hv
  have hstep := ih O' hu' hv'
  have hcomp : (O'.affChainMap R ψ 1).comp ((twistOrigami O' ψ).affChainMap R ψ⁻¹ 1) =
      LinearMap.id := by rw [twistChainMap_comp, mul_inv_cancel, affChainMap_one]
  have hcomp' : ∀ z : (Sq × Fin 2) →₀ R,
      O'.affChainMap R ψ 1 (O₀.affChainMap R ψ⁻¹ 1 z) = z := fun z ↦ by
    have hz := LinearMap.congr_fun hcomp z
    rwa [hOO', LinearMap.comp_apply, LinearMap.id_apply] at hz
  rw [hOO'] at hstep; rw [hcomp' u, hcomp' v] at hstep; exact hstep.symm

private lemma chainIntersectionPairing_twist_specialAut_aux {Sq : Type*} (R : Type*) [CommRing R]
    (φ : FreeGroup.specialAutTwo) :
    ∀ (O : Origami Sq) {x y : (Sq × Fin 2) →₀ R},
      x ∈ (twistOrigami O φ.1).Cycle1 R → y ∈ (twistOrigami O φ.1).Cycle1 R →
      O.chainIntersectionPairing R (O.affChainMap R φ.1 1 x) (O.affChainMap R φ.1 1 y) =
        (twistOrigami O φ.1).chainIntersectionPairing R x y := by
  have hmem : φ ∈ Subgroup.closure
      ({FreeGroup.cpGenA, FreeGroup.cpGenB, FreeGroup.cpGenC} : Set FreeGroup.specialAutTwo) := by
    rw [FreeGroup.closure_cpGen_eq_top]; exact Subgroup.mem_top _
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
  · intro ψ hψ O x y hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with hA | hB | hC
    · rw [congrArg Subtype.val hA] at hx hy ⊢
      exact chainIntersectionPairing_twist_cpAutA O R x hy
    · rw [congrArg Subtype.val hB] at hx hy ⊢
      have hBinv := chainIntersectionPairing_twist_inv_step Sq R FreeGroup.cpAutB⁻¹
        (fun O₀ _ _ _ hv ↦ chainIntersectionPairing_twist_cpAutBSymm O₀ R _ hv)
      rw [inv_inv] at hBinv; exact hBinv O hx hy
    · rw [congrArg Subtype.val hC] at hx hy ⊢
      exact chainIntersectionPairing_twist_cpAutC O R hx y
  · intro O x y _ _
    rw [Subgroup.coe_one, twistOrigami_one, affChainMap_one, LinearMap.id_apply,
      LinearMap.id_apply]
  · intro ψ₁ ψ₂ _ _ ih₁ ih₂ O x y hx hy
    let O₁ := twistOrigami O ψ₁.1
    have hmul : twistOrigami O (ψ₁ * ψ₂).1 = twistOrigami O₁ ψ₂.1 :=
      (twistOrigami_mul O ψ₁.1 ψ₂.1).symm
    have hx₂ : x ∈ (twistOrigami O₁ ψ₂.1).Cycle1 R := hmul ▸ hx
    have hy₂ : y ∈ (twistOrigami O₁ ψ₂.1).Cycle1 R := hmul ▸ hy
    change O.chainIntersectionPairing R (O.affChainMap R (ψ₁.1 * ψ₂.1) 1 x)
        (O.affChainMap R (ψ₁.1 * ψ₂.1) 1 y) = _
    rw [← twistChainMap_comp O R ψ₁.1 ψ₂.1, LinearMap.comp_apply, LinearMap.comp_apply,
      ih₁ O (twistChainMap_mem_cycle1 O₁ R ψ₂.1 hx₂) (twistChainMap_mem_cycle1 O₁ R ψ₂.1 hy₂),
      ih₂ O₁ hx₂ hy₂, ← hmul]
  · intro ψ _ ih O x y hx hy
    exact chainIntersectionPairing_twist_inv_step Sq R ψ.1 ih O hx hy

private lemma chainIntersectionPairing_pushforward_perm {Sq : Type*} {O O' : Origami Sq}
    {τ : Equiv.Perm Sq} (hcov : IsCovering O O' τ) (R : Type*) [CommRing R]
    (x y : (Sq × Fin 2) →₀ R) :
    O'.chainIntersectionPairing R (O.chain1Pushforward O' τ R x)
        (O.chain1Pushforward O' τ R y) =
      O.chainIntersectionPairing R x y := by
  classical
  have hlin : (O'.chainIntersectionPairing R).compl₁₂
      (O.chain1Pushforward O' τ R) (O.chain1Pushforward O' τ R) =
      O.chainIntersectionPairing R := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r₁ ↦
      Finsupp.lhom_ext' fun ⟨t, j⟩ ↦ LinearMap.ext fun r₂ ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp
    · simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        chain1Pushforward_single, chainIntersectionPairing_single_zero, Finsupp.single_apply,
        Prod.mk.injEq, and_true]
      congr 1; rw [← hcov.map_σb_inv s, τ.injective.eq_iff]
    · simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        chain1Pushforward_single, chainIntersectionPairing_single_one, Finsupp.single_apply,
        Prod.mk.injEq, and_true]
      congr 2; rw [← hcov.map_σa_inv s, τ.injective.eq_iff]
    · simp
  exact LinearMap.congr_fun (LinearMap.congr_fun hlin x) y

/-- Chain-level symplecticity on $1$-cycles: every $g \in \widetilde{\mathrm{Aff}}(O)$ preserves
`O.chainIntersectionPairing R` on $Z_1(O; R)$. -/
theorem chainIntersectionPairing_affLiftChainMap_of_mem_cycle1 {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] (g : O.AffineLiftSubgroup) {x y : O.Chain1 R}
    (hx : x ∈ O.Cycle1 R) (hy : y ∈ O.Cycle1 R) :
    O.chainIntersectionPairing R (O.affLiftChainMap R g x) (O.affLiftChainMap R g y) =
      O.chainIntersectionPairing R x y := by
  let O' := twistOrigami O g.1.1.1
  have hcov : IsCovering O O' g.1.2 :=
    ⟨((O.isAffineIntertwining_iff g.1.1.1 g.1.2).mp g.2).1,
      ((O.isAffineIntertwining_iff g.1.1.1 g.1.2).mp g.2).2⟩
  have hfact : O.affLiftChainMap R g =
      (O.affChainMap R g.1.1.1 1).comp (O.chain1Pushforward O' g.1.2 R) :=
    Finsupp.lhom_ext' fun ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by simp [affLiftChainMap_def]
  rw [hfact, LinearMap.comp_apply, LinearMap.comp_apply,
    chainIntersectionPairing_twist_specialAut_aux R g.1.1 O
      (hcov.chain1Pushforward_mem_cycle1 R hx) (hcov.chain1Pushforward_mem_cycle1 R hy),
    chainIntersectionPairing_pushforward_perm hcov R x y]

/-- **Symplecticity of `affHomologyRep`**: for every origami $O$, commutative ring $R$,
$f \in \mathrm{Aff}(O)$, and $\alpha, \beta \in H_1(O; R)$,
$\omega_O(\rho_{O, R}^{\mathrm{hom}}(f)(\alpha), \rho_{O, R}^{\mathrm{hom}}(f)(\beta)) =
\omega_O(\alpha, \beta)$. -/
@[simp, grind =]
theorem intersectionForm_affHomologyRep {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (f : O.Aff) (α β : O.Homology1 R) :
    O.intersectionForm R (O.affHomologyRep R f α) (O.affHomologyRep R f β) =
      O.intersectionForm R α β := by
  induction f using aff_induction_on with | hm g =>
  obtain ⟨z₁, rfl⟩ := O.surjective_homologyMk R α
  obtain ⟨z₂, rfl⟩ := O.surjective_homologyMk R β
  rw [affHomologyRep_affMk_homologyMk, affHomologyRep_affMk_homologyMk,
    intersectionForm_homologyMk, intersectionForm_homologyMk]
  exact O.chainIntersectionPairing_affLiftChainMap_of_mem_cycle1 R g z₁.2 z₂.2

/-- Non-vacuity witness: on a nontrivial finite origami (`Origami.torus 2`), the integral
homological representation `affHomologyRep ℤ` acts nontrivially. -/
theorem exists_nontrivial_affHomologyRep_ne_one :
    ∃ Sq : Type, Nontrivial Sq ∧ ∃ (O : Origami Sq) (f : O.Aff) (α : O.Homology1 ℤ),
      O.affHomologyRep ℤ f α ≠ α := by
  have hmem : ModularGroup.T ∈ (torus 2).veechSubgroup := by
    rw [veechSubgroup_torus]; exact Subgroup.mem_top _
  obtain ⟨f, hf⟩ := hmem
  let α : (torus 2).Homology1 ℤ :=
    (isCovering_unitProjection (torus 2)).homologyPullback ℤ
      ((homology1TrivialEquiv ℤ).symm ![0, 1])
  refine ⟨ZMod 2 × ZMod 2, inferInstance, torus 2, f, α, fun heq ↦ ?_⟩
  have hhol_α : (torus 2).holonomyMap ℤ α = ![0, 4] := by
    rw [← (isCovering_unitProjection (torus 2)).holonomyMap_homologyPushforward ℤ α,
      (isCovering_unitProjection (torus 2)).homologyPushforward_homologyPullback
        isConnected_trivial () ℤ]
    have hcard : Fintype.card {s : ZMod 2 × ZMod 2 // unitProjection _ s = ()} = 4 := by decide
    rw [hcard, map_nsmul, trivial.holonomyMap_eq_trivialEquiv_comp_pushforward,
      IsCovering.homologyPushforward_id, LinearMap.comp_id, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> rfl
  have hhol_f := congrFun ((torus 2).holonomyMap_affHomologyRep ℤ f α) 0
  rw [heq, hhol_α, hf, ModularGroup.coe_T] at hhol_f
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hhol_f

end Symplecticity

end Origami

end Dynamics
