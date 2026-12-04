module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.DerivedCovering
import Mathlib.Tactic.Group

/-!
# Quotient Gain Graphs and Covering Reconstruction

Given a free group action $\alpha \colon G \to \mathrm{Aut}(\Gamma)$ without dart inversions on a
graph with fixed-point-free dart reversal (`TauCeti.SerreGraph`), this module constructs the
quotient Serre graph $G \backslash \Gamma$, the vertex-orbit section dart lift $\widetilde{e}_s$,
and the associated quotient gain assignment $\psi_s \colon E(G \backslash \Gamma) \to G$, proves
gain antisymmetry and the section-change switching law $\psi_{s'} = \psi_s^\eta$, and establishes
the $G$-equivariant covering reconstruction isomorphism
$\widetilde{\Gamma}_0(\psi_s) \xrightarrow{\sim} \Gamma$.

## Main declarations

* `TauCeti.SerreGraph.orbitSetoidV`, `TauCeti.SerreGraph.orbitSetoidE`,
  `TauCeti.SerreGraph.orbitQuotientGraph`, `TauCeti.SerreGraph.quotientProj`.
* `TauCeti.SerreGraph.sectionDartLift`, `TauCeti.SerreGraph.quotientGain`,
  `TauCeti.SerreGraph.isGainAssignment_quotientGain`,
  `TauCeti.SerreGraph.quotientGain_smul_inv_section`.
* `TauCeti.SerreGraph.derivedQuotientIso`,
  `TauCeti.SerreGraph.quotientProj_comp_derivedQuotientIso`,
  `TauCeti.SerreGraph.derivedQuotientIso_equivV_deck`,
  `TauCeti.SerreGraph.derivedQuotientIso_equivE_deck`.
* `TauCeti.SerreGraph.exists_nontrivial_quotientGain_derivedGraph_segment`.
-/

@[expose] public section

universe u v w

namespace TauCeti.SerreGraph

section QuotientGain

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Orbit equivalence relation on the vertices `Γ.V` induced by `α : G →* Γ.Aut`. -/
def orbitSetoidV (α : G →* Γ.Aut) : Setoid Γ.V where
  r x y := ∃ g : G, α g • x = y
  iseqv := ⟨fun _ ↦ ⟨1, by rw [map_one, one_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, map_inv, inv_smul_smul]⟩,
    fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by rw [map_mul, mul_smul, hg₁, hg₂]⟩⟩

/-- Definitional unfolding of the vertex-orbit relation `TauCeti.SerreGraph.orbitSetoidV`. -/
theorem orbitSetoidV_rel_def (α : G →* Γ.Aut) (x y : Γ.V) :
    (Γ.orbitSetoidV α).r x y = ∃ g : G, α g • x = y := rfl

/-- Two vertices lie in the same `orbitSetoidV` class if and only if some `α g` maps one to the
other. -/
theorem orbitSetoidV_rel_iff (α : G →* Γ.Aut) (x y : Γ.V) :
    (Γ.orbitSetoidV α).r x y ↔ ∃ g : G, α g • x = y := Iff.rfl

/-- Orbit equivalence relation on the darts `Γ.E` induced by `α : G →* Γ.Aut`. -/
def orbitSetoidE (α : G →* Γ.Aut) : Setoid Γ.E where
  r d e := ∃ g : G, α g • d = e
  iseqv := ⟨fun _ ↦ ⟨1, by rw [map_one, one_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, map_inv, inv_smul_smul]⟩,
    fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by rw [map_mul, mul_smul, hg₁, hg₂]⟩⟩

/-- Definitional unfolding of the dart-orbit relation `TauCeti.SerreGraph.orbitSetoidE`. -/
theorem orbitSetoidE_rel_def (α : G →* Γ.Aut) (d e : Γ.E) :
    (Γ.orbitSetoidE α).r d e = ∃ g : G, α g • d = e := rfl

/-- Two darts lie in the same `orbitSetoidE` class if and only if some `α g` maps one to the
other. -/
theorem orbitSetoidE_rel_iff (α : G →* Γ.Aut) (d e : Γ.E) :
    (Γ.orbitSetoidE α).r d e ↔ ∃ g : G, α g • d = e := Iff.rfl

/-- Quotient Serre graph `G \ Γ` of a group action `α : G →* Γ.Aut` without dart inversions. -/
@[instance_reducible]
def orbitQuotientGraph (α : G →* Γ.Aut) (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    SerreGraph.{u, v} where
  V := Quotient (Γ.orbitSetoidV α)
  E := Quotient (Γ.orbitSetoidE α)
  src := Quotient.lift (fun e ↦ Quotient.mk (Γ.orbitSetoidV α) (Γ.src e)) fun _ _ ⟨g, hg⟩ ↦
    Quotient.sound ⟨g, by rw [← hg, Aut.src_smul]⟩
  rev := Quotient.lift (fun e ↦ Quotient.mk (Γ.orbitSetoidE α) (Γ.rev e)) fun _ _ ⟨g, hg⟩ ↦
    Quotient.sound ⟨g, by rw [← hg, Aut.rev_smul]⟩
  rev_rev := Quotient.ind fun e ↦ Quotient.sound ⟨1, by rw [map_one, one_smul, Γ.rev_rev]⟩
  rev_ne := Quotient.ind fun e heq ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact heq; exact hnoInv g (Γ.rev e) (by rw [Γ.rev_rev, hg])

/-- The vertex type of `Γ.orbitQuotientGraph α hnoInv` is `Quotient (Γ.orbitSetoidV α)`. -/
theorem orbitQuotientGraph_V (α : G →* Γ.Aut) (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    (Γ.orbitQuotientGraph α hnoInv).V = Quotient (Γ.orbitSetoidV α) := rfl

/-- The dart type of `Γ.orbitQuotientGraph α hnoInv` is `Quotient (Γ.orbitSetoidE α)`. -/
theorem orbitQuotientGraph_E (α : G →* Γ.Aut) (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    (Γ.orbitQuotientGraph α hnoInv).E = Quotient (Γ.orbitSetoidE α) := rfl

/-- Canonical quotient Serre-graph morphism `Γ → G \ Γ` sending vertices and darts to orbits. -/
def quotientProj (α : G →* Γ.Aut) (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    Γ.Hom (Γ.orbitQuotientGraph α hnoInv) :=
  ⟨Quotient.mk (Γ.orbitSetoidV α), Quotient.mk (Γ.orbitSetoidE α), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `TauCeti.SerreGraph.quotientProj`. -/
theorem quotientProj_def (α : G →* Γ.Aut) (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    Γ.quotientProj α hnoInv =
      ⟨Quotient.mk (Γ.orbitSetoidV α), Quotient.mk (Γ.orbitSetoidE α),
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- `quotientProj` is invariant on vertices under the `G`-action `α`. -/
@[simp, grind =]
theorem quotientProj_mapV_smul (α : G →* Γ.Aut)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (g : G) (x : Γ.V) :
    (Γ.quotientProj α hnoInv).mapV (α g • x) = (Γ.quotientProj α hnoInv).mapV x :=
  Quotient.sound ⟨g⁻¹, by rw [map_inv, inv_smul_smul]⟩

/-- `quotientProj` is invariant on darts under the `G`-action `α`. -/
@[simp, grind =]
theorem quotientProj_mapE_smul (α : G →* Γ.Aut)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (g : G) (e : Γ.E) :
    (Γ.quotientProj α hnoInv).mapE (α g • e) = (Γ.quotientProj α hnoInv).mapE e :=
  Quotient.sound ⟨g⁻¹, by rw [map_inv, inv_smul_smul]⟩

/-- `quotientProj` is surjective on vertices. -/
theorem quotientProj_mapV_surjective (α : G →* Γ.Aut)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    Function.Surjective (Γ.quotientProj α hnoInv).mapV := Quotient.mk_surjective

/-- `quotientProj` is surjective on darts. -/
theorem quotientProj_mapE_surjective (α : G →* Γ.Aut)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) :
    Function.Surjective (Γ.quotientProj α hnoInv).mapE := Quotient.mk_surjective

/-- Freeness of a group action on vertices implies freeness on darts. -/
theorem eq_one_of_smul_dart_eq (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1) {g : G} {e : Γ.E} (hge : α g • e = e) :
    g = 1 := hfree g (Γ.src e) (by rw [← Aut.src_smul, hge])

/-- Given a free action `α` without dart inversions and a vertex-orbit section `s`, every dart
orbit `e₀` contains a unique dart starting at `s (src₀ e₀)`. -/
theorem existsUnique_sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) {s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V}
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    ∃! d : Γ.E, (Γ.quotientProj α hnoInv).mapE d = e₀ ∧
      Γ.src d = s ((Γ.orbitQuotientGraph α hnoInv).src e₀) := by
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e₀
  obtain ⟨g, hg⟩ := Quotient.exact (hs ((Γ.orbitQuotientGraph α hnoInv).src ⟦d₀⟧))
  refine ⟨α g⁻¹ • d₀, ⟨Γ.quotientProj_mapE_smul α hnoInv g⁻¹ d₀, ?_⟩, fun d ⟨hd_proj, hd_src⟩ ↦ ?_⟩
  · rw [Aut.src_smul, ← hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  · obtain ⟨k, hk_eq⟩ := Quotient.exact hd_proj
    have hgk : α (k⁻¹ * g) • Γ.src d = Γ.src d :=
      (by rw [map_mul, mul_smul, hd_src] :
        α (k⁻¹ * g) • Γ.src d = α k⁻¹ • (α g • s ((Γ.orbitQuotientGraph α hnoInv).src ⟦d₀⟧))).trans
      (by rw [hg, ← hk_eq, Aut.src_smul, map_inv, inv_smul_smul])
    rw [← hk_eq, eq_of_inv_mul_eq_one (hfree (k⁻¹ * g) (Γ.src d) hgk), ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]

/-- The unique representative dart `ẽ_s(e₀) ∈ e₀` starting at `s (src₀ e₀)` determined by `s`. -/
noncomputable def sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) : Γ.E :=
  (Γ.existsUnique_sectionDartLift α hfree hnoInv hs e₀).choose

/-- Definitional unfolding of `TauCeti.SerreGraph.sectionDartLift`. -/
theorem sectionDartLift_def (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    Γ.sectionDartLift α hfree hnoInv s hs e₀ =
      (Γ.existsUnique_sectionDartLift α hfree hnoInv hs e₀).choose := rfl

/-- The representative dart `sectionDartLift` projects back to the dart orbit `e₀`. -/
@[simp, grind =]
theorem quotientProj_mapE_sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    (Γ.quotientProj α hnoInv).mapE (Γ.sectionDartLift α hfree hnoInv s hs e₀) = e₀ :=
  (Γ.existsUnique_sectionDartLift α hfree hnoInv hs e₀).choose_spec.1.1

/-- The source of `sectionDartLift` lies at `s (src₀ e₀)`. -/
@[simp, grind =]
theorem src_sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    Γ.src (Γ.sectionDartLift α hfree hnoInv s hs e₀) = s ((Γ.orbitQuotientGraph α hnoInv).src e₀) :=
  (Γ.existsUnique_sectionDartLift α hfree hnoInv hs e₀).choose_spec.1.2

/-- Uniqueness characterization of `sectionDartLift`. -/
theorem eq_sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) {s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V}
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    {e₀ : (Γ.orbitQuotientGraph α hnoInv).E} {d : Γ.E}
    (hproj : (Γ.quotientProj α hnoInv).mapE d = e₀)
    (hsrc : Γ.src d = s ((Γ.orbitQuotientGraph α hnoInv).src e₀)) :
    d = Γ.sectionDartLift α hfree hnoInv s hs e₀ :=
  (Γ.existsUnique_sectionDartLift α hfree hnoInv hs e₀).choose_spec.2 d ⟨hproj, hsrc⟩

/-- Unique group element `g : G` translating `s (tgt₀ e₀)` to `Γ.tgt (sectionDartLift ... e₀)`. -/
theorem existsUnique_quotientGain (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) {s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V}
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    ∃! g : G, Γ.tgt (Γ.sectionDartLift α hfree hnoInv s hs e₀) =
      α g • s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀) := by
  have hd_proj := Γ.quotientProj_mapE_sectionDartLift α hfree hnoInv s hs e₀
  have htgt_eq : (Γ.quotientProj α hnoInv).mapV (s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀)) =
      (Γ.quotientProj α hnoInv).mapV (Γ.tgt (Γ.sectionDartLift α hfree hnoInv s hs e₀)) :=
    (hs _).trans ((congrArg (Γ.orbitQuotientGraph α hnoInv).tgt hd_proj.symm).trans
      (Hom.map_tgt _ (Γ.quotientProj α hnoInv) _))
  obtain ⟨g, hg⟩ := Quotient.exact htgt_eq
  refine ⟨g, hg.symm, fun k (hk : Γ.tgt _ = _) ↦ ?_⟩
  have hgk : α (k⁻¹ * g) • s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀) =
      s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀) := by
    rw [map_mul, mul_smul, hg, hk, map_inv, inv_smul_smul]
  exact eq_of_inv_mul_eq_one (hfree (k⁻¹ * g) _ hgk)

/-- Quotient gain `ψ_s : (Γ.orbitQuotientGraph α hnoInv).E → G` associated to section `s`. -/
noncomputable def quotientGain (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) : G :=
  (Γ.existsUnique_quotientGain α hfree hnoInv hs e₀).choose

/-- Definitional unfolding of `TauCeti.SerreGraph.quotientGain`. -/
theorem quotientGain_def (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    Γ.quotientGain α hfree hnoInv s hs e₀ =
      (Γ.existsUnique_quotientGain α hfree hnoInv hs e₀).choose := rfl

/-- The target of `sectionDartLift` equals `α (quotientGain ... e₀) • s (tgt₀ e₀)`. -/
@[simp, grind =]
theorem tgt_sectionDartLift (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    Γ.tgt (Γ.sectionDartLift α hfree hnoInv s hs e₀) =
      α (Γ.quotientGain α hfree hnoInv s hs e₀) • s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀) :=
  (Γ.existsUnique_quotientGain α hfree hnoInv hs e₀).choose_spec.1

/-- Uniqueness characterization of `quotientGain`. -/
theorem eq_quotientGain (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) {s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V}
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    {e₀ : (Γ.orbitQuotientGraph α hnoInv).E} {g : G}
    (htgt : Γ.tgt (Γ.sectionDartLift α hfree hnoInv s hs e₀) =
      α g • s ((Γ.orbitQuotientGraph α hnoInv).tgt e₀)) :
    g = Γ.quotientGain α hfree hnoInv s hs e₀ :=
  (Γ.existsUnique_quotientGain α hfree hnoInv hs e₀).choose_spec.2 g htgt

/-- Reversing a quotient dart orbit maps `ẽ_s(rev₀ e₀)` to `α (ψ_s e₀)⁻¹ • Γ.rev (ẽ_s e₀)`. -/
theorem sectionDartLift_rev (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (e₀ : (Γ.orbitQuotientGraph α hnoInv).E) :
    Γ.sectionDartLift α hfree hnoInv s hs ((Γ.orbitQuotientGraph α hnoInv).rev e₀) =
      α (Γ.quotientGain α hfree hnoInv s hs e₀)⁻¹ •
        Γ.rev (Γ.sectionDartLift α hfree hnoInv s hs e₀) := by
  symm; refine Γ.eq_sectionDartLift α hfree hnoInv hs ?_ ?_
  · rw [Γ.quotientProj_mapE_smul, Hom.map_rev, Γ.quotientProj_mapE_sectionDartLift]
  · rw [Aut.src_smul, Γ.src_rev, Γ.tgt_sectionDartLift, ← mul_smul, ← map_mul, inv_mul_cancel,
      map_one, one_smul, (Γ.orbitQuotientGraph α hnoInv).src_rev]

/-- **Quotient gain antisymmetry**: `ψ_s (rev₀ e₀) = (ψ_s e₀)⁻¹`. -/
theorem isGainAssignment_quotientGain (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀) :
    (Γ.orbitQuotientGraph α hnoInv).IsGainAssignment
      (Γ.quotientGain α hfree hnoInv s hs) := fun e₀ ↦ by
  symm; refine Γ.eq_quotientGain α hfree hnoInv hs ?_
  rw [Γ.sectionDartLift_rev, Aut.tgt_smul, Γ.tgt_rev, Γ.src_sectionDartLift,
    (Γ.orbitQuotientGraph α hnoInv).tgt_rev]

/-- **Section-change switching law**: `s' v₀ = α (η v₀)⁻¹ • s v₀` switches `ψ_s` by `η`. -/
theorem quotientGain_smul_inv_section (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e)
    (s s' : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (hs' : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s' v₀) = v₀)
    (η : (Γ.orbitQuotientGraph α hnoInv).V → G) (hη : ∀ v₀, s' v₀ = α (η v₀)⁻¹ • s v₀) :
    Γ.quotientGain α hfree hnoInv s' hs' =
      (Γ.orbitQuotientGraph α hnoInv).switchGain (Γ.quotientGain α hfree hnoInv s hs) η := by
  ext e₀
  have hlift : Γ.sectionDartLift α hfree hnoInv s' hs' e₀ =
      α (η ((Γ.orbitQuotientGraph α hnoInv).src e₀))⁻¹ •
        Γ.sectionDartLift α hfree hnoInv s hs e₀ := by
    symm; refine Γ.eq_sectionDartLift α hfree hnoInv hs' ?_ ?_
    · rw [Γ.quotientProj_mapE_smul, Γ.quotientProj_mapE_sectionDartLift]
    · rw [Aut.src_smul, Γ.src_sectionDartLift, ← hη]
  symm; refine Γ.eq_quotientGain α hfree hnoInv hs' ?_
  rw [hlift, Aut.tgt_smul, Γ.tgt_sectionDartLift, hη,
    (Γ.orbitQuotientGraph α hnoInv).switchGain_apply, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
  congr 2; group

/-- **Covering reconstruction isomorphism** `((G \ Γ).derivedGraph ψ_s hψ_s).Iso Γ` sending
`(g, v₀) ↦ α g • s v₀` and `(g, e₀) ↦ α g • ẽ_s e₀`. -/
noncomputable def derivedQuotientIso (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀) :
    ((Γ.orbitQuotientGraph α hnoInv).derivedGraph (Γ.quotientGain α hfree hnoInv s hs)
      (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs)).Iso Γ where
  equivV := Equiv.ofBijective (fun gv ↦ α gv.1 • s gv.2) ⟨
    fun ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ h ↦ by
      have h' : α g₁ • s v₁ = α g₂ • s v₂ := h
      have hv : v₁ = v₂ := (hs v₁).symm.trans
        ((Γ.quotientProj_mapV_smul α hnoInv g₁ (s v₁)).symm.trans
          ((congrArg _ h').trans ((Γ.quotientProj_mapV_smul α hnoInv g₂ (s v₂)).trans (hs v₂))))
      subst hv
      have hg : α (g₂⁻¹ * g₁) • s v₁ = s v₁ := by rw [map_mul, mul_smul, h', map_inv, inv_smul_smul]
      exact Prod.ext (eq_of_inv_mul_eq_one (hfree (g₂⁻¹ * g₁) (s v₁) hg)).symm rfl,
    fun x ↦ let ⟨g, hg⟩ := Quotient.exact (hs ((Γ.quotientProj α hnoInv).mapV x)); ⟨(g, _), hg⟩⟩
  equivE := Equiv.ofBijective (fun ge ↦ α ge.1 • Γ.sectionDartLift α hfree hnoInv s hs ge.2) ⟨
    fun ⟨g₁, e₁⟩ ⟨g₂, e₂⟩ h ↦ by
      have h' : α g₁ • Γ.sectionDartLift α hfree hnoInv s hs e₁ =
          α g₂ • Γ.sectionDartLift α hfree hnoInv s hs e₂ := h
      have he : e₁ = e₂ :=
        (Γ.quotientProj_mapE_sectionDartLift α hfree hnoInv s hs e₁).symm.trans
          ((Γ.quotientProj_mapE_smul α hnoInv g₁ _).symm.trans ((congrArg _ h').trans
            ((Γ.quotientProj_mapE_smul α hnoInv g₂ _).trans
              (Γ.quotientProj_mapE_sectionDartLift α hfree hnoInv s hs e₂))))
      subst he
      have hg : α (g₂⁻¹ * g₁) • Γ.sectionDartLift α hfree hnoInv s hs e₁ =
          Γ.sectionDartLift α hfree hnoInv s hs e₁ := by
        rw [map_mul, mul_smul, h', map_inv, inv_smul_smul]
      exact Prod.ext (eq_of_inv_mul_eq_one (Γ.eq_one_of_smul_dart_eq α hfree hg)).symm rfl,
    fun d ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact
        (Γ.quotientProj_mapE_sectionDartLift α hfree hnoInv s hs ((Γ.quotientProj α hnoInv).mapE d))
      exact ⟨(g, _), hg⟩⟩
  map_src := fun ⟨g, e₀⟩ ↦ by
    change Γ.src (α g • Γ.sectionDartLift α hfree hnoInv s hs e₀) =
      α g • s ((Γ.orbitQuotientGraph α hnoInv).src e₀)
    rw [Aut.src_smul, Γ.src_sectionDartLift]
  map_rev := fun ⟨g, e₀⟩ ↦ by
    change α (g * Γ.quotientGain α hfree hnoInv s hs e₀) •
        Γ.sectionDartLift α hfree hnoInv s hs ((Γ.orbitQuotientGraph α hnoInv).rev e₀) =
      Γ.rev (α g • Γ.sectionDartLift α hfree hnoInv s hs e₀)
    rw [Γ.sectionDartLift_rev, ← mul_smul, ← map_mul, mul_inv_cancel_right, Aut.rev_smul]

/-- Evaluation of the vertex equivalence of `Γ.derivedQuotientIso` at `(g, v₀)`. -/
@[simp, grind =]
theorem derivedQuotientIso_equivV_apply (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (gv : G × (Γ.orbitQuotientGraph α hnoInv).V) :
    (Γ.derivedQuotientIso α hfree hnoInv s hs).equivV gv = α gv.1 • s gv.2 := rfl

/-- Evaluation of the dart equivalence of `Γ.derivedQuotientIso` at `(g, e₀)`. -/
@[simp, grind =]
theorem derivedQuotientIso_equivE_apply (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀)
    (ge : G × (Γ.orbitQuotientGraph α hnoInv).E) :
    (Γ.derivedQuotientIso α hfree hnoInv s hs).equivE ge =
      α ge.1 • Γ.sectionDartLift α hfree hnoInv s hs ge.2 := rfl

/-- `derivedQuotientIso` commutes with covering projections to `Γ.orbitQuotientGraph α hnoInv`. -/
@[simp, grind =]
theorem quotientProj_comp_derivedQuotientIso (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀) :
    Hom.comp (Γ.quotientProj α hnoInv) (Γ.derivedQuotientIso α hfree hnoInv s hs).toHom =
      (Γ.orbitQuotientGraph α hnoInv).derivedProj
        (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs) := by
  apply Hom.ext <;> ext x <;> simp [Hom.comp_mapV, Hom.comp_mapE, hs]

/-- `G`-equivariance of `derivedQuotientIso` on vertices under `derivedDeckHom` and `α`. -/
theorem derivedQuotientIso_equivV_deck (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀) (h : G)
    (gv : ((Γ.orbitQuotientGraph α hnoInv).derivedGraph (Γ.quotientGain α hfree hnoInv s hs)
      (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs)).V) :
    (Γ.derivedQuotientIso α hfree hnoInv s hs).equivV
      (((Γ.orbitQuotientGraph α hnoInv).derivedDeckHom
        (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs) h) • gv) =
      α h • (Γ.derivedQuotientIso α hfree hnoInv s hs).equivV gv := by
  rw [derivedDeckHom_smul_vertex, derivedQuotientIso_equivV_apply,
    derivedQuotientIso_equivV_apply, map_mul, mul_smul]

/-- `G`-equivariance of `derivedQuotientIso` on darts under `derivedDeckHom` and `α`. -/
theorem derivedQuotientIso_equivE_deck (α : G →* Γ.Aut)
    (hfree : ∀ (g : G) (x : Γ.V), α g • x = x → g = 1)
    (hnoInv : ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e) (s : (Γ.orbitQuotientGraph α hnoInv).V → Γ.V)
    (hs : ∀ v₀, (Γ.quotientProj α hnoInv).mapV (s v₀) = v₀) (h : G)
    (ge : ((Γ.orbitQuotientGraph α hnoInv).derivedGraph
      (Γ.quotientGain α hfree hnoInv s hs)
      (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs)).E) :
    (Γ.derivedQuotientIso α hfree hnoInv s hs).equivE
      (((Γ.orbitQuotientGraph α hnoInv).derivedDeckHom
        (Γ.isGainAssignment_quotientGain α hfree hnoInv s hs) h) • ge) =
      α h • (Γ.derivedQuotientIso α hfree hnoInv s hs).equivE ge := by
  rw [derivedDeckHom_smul_dart, derivedQuotientIso_equivE_apply,
    derivedQuotientIso_equivE_apply, map_mul, mul_smul]

/-- Active `[Nontrivial]` witness on `(segment.derivedGraph segmentSignGain ...)` with `G = ℤˣ`
exhibiting a non-identity quotient gain `-1`. -/
theorem exists_nontrivial_quotientGain_derivedGraph_segment :
    let cov := segment.derivedGraph segmentSignGain isGainAssignment_segmentSignGain
    let α := segment.derivedDeckHom isGainAssignment_segmentSignGain
    ∃ (hfree : ∀ (g : ℤˣ) (x : cov.V), α g • x = x → g = 1)
      (hnoInv : ∀ (g : ℤˣ) (e : cov.E), α g • e ≠ cov.rev e)
      (s : (cov.orbitQuotientGraph α hnoInv).V → cov.V)
      (hs : ∀ v₀, (cov.quotientProj α hnoInv).mapV (s v₀) = v₀),
      ∃ e₀ : (cov.orbitQuotientGraph α hnoInv).E,
        cov.quotientGain α hfree hnoInv s hs e₀ = -1 := by
  let hψ := isGainAssignment_segmentSignGain
  let cov := segment.derivedGraph segmentSignGain hψ
  let α := segment.derivedDeckHom hψ
  have hfree : ∀ (g : ℤˣ) (x : cov.V), α g • x = x → g = 1 :=
    fun _ _ hx ↦ segment.eq_one_of_derivedDeckHom_smul_vertex_eq hψ hx
  have hnoInv : ∀ (g : ℤˣ) (e : cov.E), α g • e ≠ cov.rev e :=
    segment.derivedDeckHom_smul_ne_rev hψ
  let s : (cov.orbitQuotientGraph α hnoInv).V → cov.V :=
    Quotient.lift (fun gv ↦ ((1 : ℤˣ), gv.2)) fun _ _ ⟨g, hg⟩ ↦ by
      rw [← hg, derivedDeckHom_smul_vertex]
  have hs : ∀ v₀, (cov.quotientProj α hnoInv).mapV (s v₀) = v₀ :=
    Quotient.ind fun ⟨g, b⟩ ↦ Quotient.sound ⟨g, by
      have hsmul := segment.derivedDeckHom_smul_vertex hψ g ((1 : ℤˣ), b)
      rwa [mul_one] at hsmul⟩
  let b_true : segment.E := true
  let b_false : segment.V := false
  let d₀ : cov.E := ((1 : ℤˣ), b_true)
  let e₀ := (cov.quotientProj α hnoInv).mapE d₀
  refine ⟨hfree, hnoInv, s, hs, e₀, ?_⟩
  have hlift : d₀ = cov.sectionDartLift α hfree hnoInv s hs e₀ :=
    cov.eq_sectionDartLift α hfree hnoInv hs rfl rfl
  symm; refine cov.eq_quotientGain α hfree hnoInv hs ?_
  rw [← hlift]
  have hs_false : s ((cov.orbitQuotientGraph α hnoInv).tgt e₀) = (((1 : ℤˣ), b_false) : cov.V) := by
    rw [Hom.map_tgt _ (cov.quotientProj α hnoInv) d₀]; rfl
  rw [hs_false]
  have h1 : cov.tgt d₀ = (((-1 : ℤˣ) * 1, b_false) : cov.V) := by
    rw [segment.derivedGraph_tgt segmentSignGain hψ d₀]
    exact Prod.ext (by rw [one_mul, mul_one, segmentSignGain_apply]) rfl
  exact h1.trans (segment.derivedDeckHom_smul_vertex hψ (-1) ((1 : ℤˣ), b_false)).symm

end QuotientGain

end TauCeti.SerreGraph
