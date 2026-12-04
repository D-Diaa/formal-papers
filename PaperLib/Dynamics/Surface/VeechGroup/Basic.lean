module

public import PaperLib.Dynamics.Surface.RankTwoAut
public import PaperLib.Dynamics.Surface.SchreierHomology

/-!
# Combinatorial Affine Groups, Veech Groups, and Vertex Actions

Building on `PaperLib.Dynamics.Surface.Origami`, `PaperLib.Dynamics.Surface.SchreierHomology`,
and `PaperLib.Dynamics.Surface.RankTwoAut`, this module develops the combinatorial affine group
$\mathrm{Aff}(O)$ and Veech group $\mathrm{SL}(O) \le \mathrm{SL}_2(\mathbb{Z})$ of an origami
$O = (\sigma_a, \sigma_b)$, proves the exact Veech sequence
$1 \to \mathrm{Aut}(O) \xrightarrow{j_O} \mathrm{Aff}(O) \xrightarrow{D_O} \mathrm{SL}(O) \to 1$
and the trivial-origami isomorphism $\mathrm{Aff}(E) \simeq^* \mathrm{SL}_2(\mathbb{Z})$, and
constructs the canonical vertex action $\Psi_O : \mathrm{Aff}(O) \to^* \mathrm{Sym}(V(O))$
preserving vertex ramification indices and zero orders.

## Main declarations

- `Dynamics.Origami.IsAffineIntertwining`, `Dynamics.Origami.AffineLiftSubgroup`,
  `Dynamics.Origami.innerAffineHom`, `Dynamics.Origami.affineInnerSubgroup`,
  `Dynamics.Origami.Aff`, `Dynamics.Origami.affMk`, `Dynamics.Origami.affLift`: affine intertwining
  relation, lift subgroup $\widetilde{\mathrm{Aff}}(O)$, normal inner monodromy subgroup
  $N_{\mathrm{inn}}(O)$, and quotient combinatorial affine group $\mathrm{Aff}(O)$.
- `Dynamics.Origami.affDerivative`, `Dynamics.Origami.veechSubgroup`, `Dynamics.Origami.autToAff`,
  `Dynamics.Origami.autToAff_injective`, `Dynamics.Origami.ker_affDerivative_eq_range_autToAff`,
  `Dynamics.Origami.surjective_affDerivative_rangeRestrict`,
  `Dynamics.Origami.affTrivialMulEquivSL`, `Dynamics.Origami.veechSubgroup_trivial`: affine
  derivative $D_O$, Veech group $\mathrm{SL}(O)$, exact Veech sequence, and trivial-origami
  isomorphism $\mathrm{Aff}(E) \simeq^* \mathrm{SL}_2(\mathbb{Z})$.
- `Dynamics.Origami.affVertexHom`, `Dynamics.Origami.affVertexHom_affMk_vertexMk`,
  `Dynamics.Origami.affVertexHom_autToAff`, `Dynamics.Origami.vertexRamification_affVertexHom`,
  `Dynamics.Origami.vertexZeroOrder_affVertexHom`: canonical vertex action $\Psi_O$ preserving
  ramification indices and zero orders.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Free-Monodromy Bridges, Affine Intertwining, and Combinatorial Affine Group -/

section AffineGroup

variable {Sq : Type*}

/-- `FreeGroup.cornerWordTwo` coincides with `Origami.cornerWord`. -/
@[grind =] lemma cornerWordTwo_eq_cornerWord : FreeGroup.cornerWordTwo = cornerWord :=
  FreeGroup.cornerWordTwo_def.trans cornerWord_def.symm

/-- Evaluating `O.freeMonodromyHom` on `FreeGroup.cornerWordTwo` gives `O.cornerPerm`. -/
@[grind =] lemma freeMonodromyHom_cornerWordTwo (O : Origami Sq) :
    O.freeMonodromyHom FreeGroup.cornerWordTwo = O.cornerPerm := by
  rw [cornerWordTwo_eq_cornerWord, O.freeMonodromyHom_cornerWord]

/-- Every free-monodromy image `O.freeMonodromyHom w` belongs to `O.monodromySubgroup`. -/
@[simp] lemma freeMonodromyHom_mem_monodromySubgroup (O : Origami Sq) (w : FreeGroup (Fin 2)) :
    O.freeMonodromyHom w ∈ O.monodromySubgroup := by
  rw [← O.range_freeMonodromyHom]; exact ⟨w, rfl⟩

/-- In a connected origami $O$, any square $s_1$ is carried to any square $s_2$ by
`O.freeMonodromyHom w` for some word $w \in F_2$. -/
theorem IsConnected.exists_freeMonodromyHom_apply {O : Origami Sq} (hO : O.IsConnected)
    (s₁ s₂ : Sq) : ∃ w : FreeGroup (Fin 2), O.freeMonodromyHom w s₁ = s₂ := by
  obtain ⟨g, hg, hgs⟩ := hO.exists_monodromy_apply s₁ s₂
  rw [← O.range_freeMonodromyHom] at hg
  obtain ⟨w, rfl⟩ := hg
  exact ⟨w, hgs⟩

/-- Affine intertwining relation for an origami $O$: a pair $(\varphi, \tau) \in
\mathrm{Aut}(F_2) \times \mathrm{Sym}(\mathrm{Sq})$ intertwines $O$ if
$\tau(\rho_O(w)(s)) = \rho_O(\varphi(w))(\tau(s))$ for all $w \in F_2$ and $s \in \mathrm{Sq}$. -/
def IsAffineIntertwining (O : Origami Sq) (φ : MulAut (FreeGroup (Fin 2)))
    (τ : Equiv.Perm Sq) : Prop :=
  ∀ (w : FreeGroup (Fin 2)) (s : Sq), τ (O.freeMonodromyHom w s) = O.freeMonodromyHom (φ w) (τ s)

/-- Definitional unfolding of `Origami.IsAffineIntertwining`. -/
lemma isAffineIntertwining_def (O : Origami Sq) (φ : MulAut (FreeGroup (Fin 2)))
    (τ : Equiv.Perm Sq) :
    O.IsAffineIntertwining φ τ =
      (∀ (w : FreeGroup (Fin 2)) (s : Sq),
        τ (O.freeMonodromyHom w s) = O.freeMonodromyHom (φ w) (τ s)) := rfl

/-- Applying an intertwining pair $(\varphi, \tau)$ to `O.freeMonodromyHom w s`. -/
lemma IsAffineIntertwining.map_freeMonodromyHom {O : Origami Sq}
    {φ : MulAut (FreeGroup (Fin 2))} {τ : Equiv.Perm Sq} (h : O.IsAffineIntertwining φ τ)
    (w : FreeGroup (Fin 2)) (s : Sq) :
    τ (O.freeMonodromyHom w s) = O.freeMonodromyHom (φ w) (τ s) := h w s

/-- Generator characterization of `Origami.IsAffineIntertwining` on the two free generators
`FreeGroup.of 0` and `FreeGroup.of 1`. -/
@[simp, grind =] theorem isAffineIntertwining_iff (O : Origami Sq) (φ : MulAut (FreeGroup (Fin 2)))
    (τ : Equiv.Perm Sq) :
    O.IsAffineIntertwining φ τ ↔
      (∀ s : Sq, τ (O.σa s) = O.freeMonodromyHom (φ (FreeGroup.of 0)) (τ s)) ∧
        (∀ s : Sq, τ (O.σb s) = O.freeMonodromyHom (φ (FreeGroup.of 1)) (τ s)) := by
  refine ⟨fun h ↦ ⟨fun s ↦ by simpa using h (FreeGroup.of 0) s,
    fun s ↦ by simpa using h (FreeGroup.of 1) s⟩, fun ⟨h₀, h₁⟩ w s ↦ ?_⟩
  have hhom : (MulAut.conj τ).toMonoidHom.comp O.freeMonodromyHom =
      O.freeMonodromyHom.comp φ.toMonoidHom := FreeGroup.ext_hom _ _ fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · ext t; simpa [MulAut.conj_apply, Equiv.Perm.mul_apply] using h₀ (τ⁻¹ t)
    · ext t; simpa [MulAut.conj_apply, Equiv.Perm.mul_apply] using h₁ (τ⁻¹ t)
  simpa [MulAut.conj_apply, Equiv.Perm.mul_apply] using
    congrArg (fun f : FreeGroup (Fin 2) →* Equiv.Perm Sq ↦ f w (τ s)) hhom

/-- The identity pair $(1, 1)$ satisfies `Origami.IsAffineIntertwining`. -/
lemma isAffineIntertwining_one (O : Origami Sq) : O.IsAffineIntertwining 1 1 := fun _ _ ↦ rfl

/-- `Origami.IsAffineIntertwining` is closed under componentwise multiplication. -/
lemma IsAffineIntertwining.mul {O : Origami Sq} {φ₁ φ₂ : MulAut (FreeGroup (Fin 2))}
    {τ₁ τ₂ : Equiv.Perm Sq} (h₁ : O.IsAffineIntertwining φ₁ τ₁)
    (h₂ : O.IsAffineIntertwining φ₂ τ₂) : O.IsAffineIntertwining (φ₁ * φ₂) (τ₁ * τ₂) :=
  fun w s ↦ by simp [Equiv.Perm.mul_apply, h₂.map_freeMonodromyHom, h₁.map_freeMonodromyHom]

/-- `Origami.IsAffineIntertwining` is closed under componentwise inversion. -/
lemma IsAffineIntertwining.inv {O : Origami Sq} {φ : MulAut (FreeGroup (Fin 2))}
    {τ : Equiv.Perm Sq} (h : O.IsAffineIntertwining φ τ) : O.IsAffineIntertwining φ⁻¹ τ⁻¹ :=
  fun w s ↦ τ.injective <| (τ.apply_symm_apply _).trans <| by
    simpa using (h.map_freeMonodromyHom (φ⁻¹ w) (τ⁻¹ s)).symm

/-- With trivial free-group automorphism $\varphi = 1$, `O.IsAffineIntertwining 1 τ` is equivalent
to `O.IsTranslationAut τ`. -/
theorem isAffineIntertwining_one_left_iff (O : Origami Sq) (τ : Equiv.Perm Sq) :
    O.IsAffineIntertwining 1 τ ↔ O.IsTranslationAut τ := by simp

/-- Every inner monodromy pair $(\mathrm{conj}(u), \rho_O(u))$ intertwines $O$. -/
lemma isAffineIntertwining_conj (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    O.IsAffineIntertwining (MulAut.conj u) (O.freeMonodromyHom u) :=
  fun w s ↦ by simp [MulAut.conj_apply, Equiv.Perm.mul_apply]

/-- The affine lift subgroup $\widetilde{\mathrm{Aff}}(O) \le \mathrm{SAut}(F_2) \times
\mathrm{Sym}(\mathrm{Sq})$ consisting of orientation-preserving pairs intertwining $O$. -/
def AffineLiftSubgroup (O : Origami Sq) :
    Subgroup (FreeGroup.specialAutTwo × Equiv.Perm Sq) where
  carrier := {p | O.IsAffineIntertwining p.1.1 p.2}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := O.isAffineIntertwining_one
  inv_mem' h := h.inv

/-- Definitional unfolding of the carrier of `Origami.AffineLiftSubgroup`. -/
lemma affineLiftSubgroup_def (O : Origami Sq) :
    (O.AffineLiftSubgroup : Set (FreeGroup.specialAutTwo × Equiv.Perm Sq)) =
      {p | O.IsAffineIntertwining p.1.1 p.2} := rfl

/-- Membership characterization of `Origami.AffineLiftSubgroup`. -/
@[simp, grind =] lemma mem_affineLiftSubgroup_iff (O : Origami Sq)
    (p : FreeGroup.specialAutTwo × Equiv.Perm Sq) :
    p ∈ O.AffineLiftSubgroup ↔ O.IsAffineIntertwining p.1.1 p.2 := Iff.rfl

/-- Inner monodromy homomorphism $\iota_O : F_2 \to^* \widetilde{\mathrm{Aff}}(O)$ sending
$u \mapsto (\mathrm{conj}(u), \rho_O(u))$. -/
def innerAffineHom (O : Origami Sq) : FreeGroup (Fin 2) →* O.AffineLiftSubgroup where
  toFun u := ⟨(⟨MulAut.conj u, FreeGroup.conj_mem_specialAutTwo u⟩, O.freeMonodromyHom u),
    O.isAffineIntertwining_conj u⟩
  map_one' := by ext <;> simp
  map_mul' u v := by ext <;> simp

/-- Definitional unfolding of `Origami.innerAffineHom`. -/
lemma innerAffineHom_def (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    O.innerAffineHom u = ⟨(⟨MulAut.conj u, FreeGroup.conj_mem_specialAutTwo u⟩,
      O.freeMonodromyHom u), O.isAffineIntertwining_conj u⟩ := rfl

/-- The free-group automorphism component of `O.innerAffineHom u` is `MulAut.conj u`. -/
@[simp, grind =] lemma innerAffineHom_fst_coe (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    (O.innerAffineHom u).1.1.1 = MulAut.conj u := rfl

/-- The square-permutation component of `O.innerAffineHom u` is `O.freeMonodromyHom u`. -/
@[simp, grind =] lemma innerAffineHom_snd (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    (O.innerAffineHom u).1.2 = O.freeMonodromyHom u := rfl

/-- The inner monodromy subgroup $N_{\mathrm{inn}}(O) := \mathrm{im}(\iota_O) \le
\widetilde{\mathrm{Aff}}(O)$. -/
def affineInnerSubgroup (O : Origami Sq) : Subgroup O.AffineLiftSubgroup :=
  O.innerAffineHom.range

/-- Definitional unfolding of `Origami.affineInnerSubgroup`. -/
lemma affineInnerSubgroup_def (O : Origami Sq) :
    O.affineInnerSubgroup = O.innerAffineHom.range := rfl

/-- Membership characterization of `Origami.affineInnerSubgroup`. -/
@[simp, grind =] lemma mem_affineInnerSubgroup_iff (O : Origami Sq) (g : O.AffineLiftSubgroup) :
    g ∈ O.affineInnerSubgroup ↔ ∃ u : FreeGroup (Fin 2), O.innerAffineHom u = g := Iff.rfl

/-- Conjugation formula $g \cdot \iota_O(u) \cdot g^{-1} = \iota_O(\varphi(u))$ in
`O.AffineLiftSubgroup`. -/
theorem conj_innerAffineHom (O : Origami Sq) (g : O.AffineLiftSubgroup)
    (u : FreeGroup (Fin 2)) : g * O.innerAffineHom u * g⁻¹ = O.innerAffineHom (g.1.1.1 u) := by
  apply Subtype.ext; refine Prod.ext (Subtype.ext ?_) ?_
  · refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i ↦ ?_)
    change (g.1.1.1 * MulAut.conj u * g.1.1.1⁻¹) (FreeGroup.of i) =
      MulAut.conj (g.1.1.1 u) (FreeGroup.of i)
    simp [MulAut.conj_apply]
  · ext s
    simpa [Equiv.Perm.mul_apply] using g.2.map_freeMonodromyHom u (g.1.2⁻¹ s)

/-- Normality of the inner monodromy subgroup $N_{\mathrm{inn}}(O) \trianglelefteq
\widetilde{\mathrm{Aff}}(O)$. -/
instance instNormalAffineInnerSubgroup (O : Origami Sq) : O.affineInnerSubgroup.Normal where
  conj_mem n hn g := by obtain ⟨u, rfl⟩ := hn; exact ⟨g.1.1.1 u, (O.conj_innerAffineHom g u).symm⟩

/-- The combinatorial affine group $\mathrm{Aff}(O) := \widetilde{\mathrm{Aff}}(O) /
N_{\mathrm{inn}}(O)$ of an origami $O$. -/
def Aff (O : Origami Sq) : Type _ := O.AffineLiftSubgroup ⧸ O.affineInnerSubgroup

/-- Definitional unfolding of `Origami.Aff`. -/
lemma Aff_def (O : Origami Sq) : O.Aff = (O.AffineLiftSubgroup ⧸ O.affineInnerSubgroup) := rfl

/-- Group structure on `O.Aff`. -/
instance instGroupAff (O : Origami Sq) : Group O.Aff :=
  inferInstanceAs (Group (O.AffineLiftSubgroup ⧸ O.affineInnerSubgroup))

/-- Canonical quotient homomorphism $\pi_{\mathrm{Aff}} : \widetilde{\mathrm{Aff}}(O) \to^*
\mathrm{Aff}(O)$. -/
def affMk (O : Origami Sq) : O.AffineLiftSubgroup →* O.Aff :=
  QuotientGroup.mk' O.affineInnerSubgroup

/-- Definitional unfolding of `Origami.affMk`. -/
lemma affMk_def (O : Origami Sq) : O.affMk = QuotientGroup.mk' O.affineInnerSubgroup := rfl

/-- Surjectivity of the affine quotient map `O.affMk`. -/
theorem affMk_surjective (O : Origami Sq) : Function.Surjective O.affMk :=
  QuotientGroup.mk'_surjective O.affineInnerSubgroup

/-- The kernel of `O.affMk` equals `O.affineInnerSubgroup`. -/
@[simp, grind =] theorem ker_affMk (O : Origami Sq) : O.affMk.ker = O.affineInnerSubgroup :=
  QuotientGroup.ker_mk' O.affineInnerSubgroup

/-- Every inner monodromy lift `O.innerAffineHom u` maps to `1` under `O.affMk`. -/
@[simp, grind =] lemma affMk_innerAffineHom (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    O.affMk (O.innerAffineHom u) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

/-- `O.affMk g = 1` iff `g` lies in `O.affineInnerSubgroup`. -/
lemma affMk_eq_one_iff (O : Origami Sq) (g : O.AffineLiftSubgroup) :
    O.affMk g = 1 ↔ g ∈ O.affineInnerSubgroup :=
  QuotientGroup.eq_one_iff g

/-- Two affine lifts represent the same element of `O.Aff` iff their quotient lies in
`O.affineInnerSubgroup`. -/
lemma affMk_eq_iff (O : Origami Sq) (g₁ g₂ : O.AffineLiftSubgroup) :
    O.affMk g₁ = O.affMk g₂ ↔ g₁⁻¹ * g₂ ∈ O.affineInnerSubgroup :=
  QuotientGroup.eq

/-- Quotient induction principle for `O.Aff` along `O.affMk`. -/
@[elab_as_elim]
lemma aff_induction_on {O : Origami Sq} {motive : O.Aff → Prop} (f : O.Aff)
    (hm : ∀ g : O.AffineLiftSubgroup, motive (O.affMk g)) : motive f := by
  obtain ⟨g, rfl⟩ := O.affMk_surjective f; exact hm g

/-- Quotient-lift constructor for group homomorphisms out of `O.Aff`. -/
def affLift {G : Type*} [Group G] (O : Origami Sq) (ψ : O.AffineLiftSubgroup →* G)
    (hψ : ∀ u : FreeGroup (Fin 2), ψ (O.innerAffineHom u) = 1) : O.Aff →* G :=
  QuotientGroup.lift O.affineInnerSubgroup ψ fun x hx ↦ by obtain ⟨u, rfl⟩ := hx; exact hψ u

/-- Definitional unfolding of `Origami.affLift`. -/
lemma affLift_def {G : Type*} [Group G] (O : Origami Sq) (ψ : O.AffineLiftSubgroup →* G)
    (hψ : ∀ u : FreeGroup (Fin 2), ψ (O.innerAffineHom u) = 1) :
    O.affLift ψ hψ = QuotientGroup.lift O.affineInnerSubgroup ψ (fun _ hx ↦ by
      obtain ⟨u, rfl⟩ := hx; exact hψ u) := rfl

/-- Evaluation of `O.affLift ψ hψ` on a quotient class `O.affMk g`. -/
@[simp, grind =] lemma affLift_affMk {G : Type*} [Group G] (O : Origami Sq)
    (ψ : O.AffineLiftSubgroup →* G) (hψ : ∀ u : FreeGroup (Fin 2), ψ (O.innerAffineHom u) = 1)
    (g : O.AffineLiftSubgroup) : O.affLift ψ hψ (O.affMk g) = ψ g := rfl

end AffineGroup

/-! ### 2. Affine Derivative, Veech Group, and Exact Veech Sequence -/

section VeechExactSequence

variable {Sq : Type*}

/-- Every inner monodromy lift has trivial $\mathrm{SL}_2(\mathbb{Z})$ abelianization matrix. -/
lemma specialAutTwoToSL_innerAffineHom (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    FreeGroup.specialAutTwoToSL (O.innerAffineHom u).1.1 = 1 := by
  apply Subtype.ext
  rw [FreeGroup.coe_specialAutTwoToSL, innerAffineHom_fst_coe, FreeGroup.abMatrixTwo_conj]
  rfl

/-- Affine derivative homomorphism $D_O : \mathrm{Aff}(O) \to^* \mathrm{SL}_2(\mathbb{Z})$
descending $(\varphi, \tau) \mapsto \mathrm{ab}_+(\varphi)$. -/
def affDerivative (O : Origami Sq) : O.Aff →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  O.affLift
    ⟨⟨fun g ↦ FreeGroup.specialAutTwoToSL g.1.1, map_one _⟩, fun x y ↦ map_mul _ x.1.1 y.1.1⟩
    O.specialAutTwoToSL_innerAffineHom

/-- Definitional unfolding of `Origami.affDerivative`. -/
lemma affDerivative_def (O : Origami Sq) :
    O.affDerivative = O.affLift
      ⟨⟨fun g ↦ FreeGroup.specialAutTwoToSL g.1.1, map_one _⟩, fun x y ↦ map_mul _ x.1.1 y.1.1⟩
      O.specialAutTwoToSL_innerAffineHom := rfl

/-- Evaluation of `O.affDerivative` on a quotient class `O.affMk g`. -/
@[simp, grind =] lemma affDerivative_affMk (O : Origami Sq) (g : O.AffineLiftSubgroup) :
    O.affDerivative (O.affMk g) = FreeGroup.specialAutTwoToSL g.1.1 := rfl

/-- The Veech group $\mathrm{SL}(O) := \mathrm{im}(D_O) \le \mathrm{SL}_2(\mathbb{Z})$ of $O$. -/
def veechSubgroup (O : Origami Sq) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  O.affDerivative.range

/-- Definitional unfolding of `Origami.veechSubgroup`. -/
lemma veechSubgroup_def (O : Origami Sq) : O.veechSubgroup = O.affDerivative.range := rfl

/-- Membership characterization of `Origami.veechSubgroup`. -/
@[simp, grind =]
lemma mem_veechSubgroup_iff (O : Origami Sq) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A ∈ O.veechSubgroup ↔ ∃ f : O.Aff, O.affDerivative f = A := Iff.rfl

/-- Lift-level characterization of membership in `O.veechSubgroup`. -/
theorem mem_veechSubgroup_iff_exists_lift (O : Origami Sq)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A ∈ O.veechSubgroup ↔ ∃ (φ : FreeGroup.specialAutTwo) (τ : Equiv.Perm Sq),
      O.IsAffineIntertwining φ.1 τ ∧ FreeGroup.specialAutTwoToSL φ = A := by
  rw [mem_veechSubgroup_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨φ, τ, hτ, hA⟩ ↦
    ⟨O.affMk ⟨(φ, τ), (O.mem_affineLiftSubgroup_iff _).mpr hτ⟩, hA⟩⟩
  obtain ⟨⟨⟨φ, τ⟩, hτ⟩, rfl⟩ := O.affMk_surjective f
  exact ⟨φ, τ, hτ, hf⟩

/-- Canonical homomorphism $j_O : \mathrm{Aut}(O) \to^* \mathrm{Aff}(O)$ sending a translation
automorphism $\tau$ to $\pi_{\mathrm{Aff}}(1, \tau)$. -/
def autToAff (O : Origami Sq) : O.autSubgroup →* O.Aff where
  toFun τ := O.affMk ⟨(1, τ.1), (O.mem_affineLiftSubgroup_iff (1, τ.1)).mpr
    ((O.isAffineIntertwining_one_left_iff τ.1).mpr ((O.mem_autSubgroup_iff τ.1).mp τ.2))⟩
  map_one' := map_one O.affMk
  map_mul' u v := by rw [← map_mul]; rfl

/-- Definitional unfolding of `Origami.autToAff`. -/
lemma autToAff_def (O : Origami Sq) (τ : O.autSubgroup) :
    O.autToAff τ = O.affMk ⟨(1, τ.1), (O.mem_affineLiftSubgroup_iff (1, τ.1)).mpr
      ((O.isAffineIntertwining_one_left_iff τ.1).mpr ((O.mem_autSubgroup_iff τ.1).mp τ.2))⟩ := rfl

/-- **Injectivity in the Veech exact sequence**: `O.autToAff : O.autSubgroup →* O.Aff` is
injective. -/
theorem autToAff_injective (O : Origami Sq) : Function.Injective O.autToAff := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro τ hτ
  rw [MonoidHom.mem_ker, autToAff_def, affMk_eq_one_iff, mem_affineInnerSubgroup_iff] at hτ
  obtain ⟨u, hu⟩ := hτ
  have hconj : MulAut.conj u = 1 := congrArg (fun g : O.AffineLiftSubgroup ↦ g.1.1.1) hu
  have hu1 : u = 1 := FreeGroup.conj_injective_two (hconj.trans (map_one _).symm)
  have hperm : O.freeMonodromyHom u = τ.1 := congrArg (fun g : O.AffineLiftSubgroup ↦ g.1.2) hu
  subst hu1
  exact Subtype.ext (hperm.symm.trans (map_one O.freeMonodromyHom))

/-- Every translation automorphism $\tau \in \mathrm{Aut}(O)$ has trivial affine derivative. -/
@[simp, grind =] lemma affDerivative_autToAff (O : Origami Sq) (τ : O.autSubgroup) :
    O.affDerivative (O.autToAff τ) = 1 := by
  rw [autToAff_def, affDerivative_affMk, map_one]

/-- **Middle exactness of the Veech exact sequence**: $\ker(D_O) = \mathrm{im}(j_O)$. -/
theorem ker_affDerivative_eq_range_autToAff (O : Origami Sq) :
    O.affDerivative.ker = O.autToAff.range := by
  refine le_antisymm (fun f hf ↦ ?_) (by rintro f ⟨τ, rfl⟩; exact O.affDerivative_autToAff τ)
  induction f using aff_induction_on with | hm g =>
  rcases g with ⟨⟨φ, τ⟩, hφτ⟩
  rw [MonoidHom.mem_ker, affDerivative_affMk] at hf
  have hab : FreeGroup.abMatrixTwo φ.1 = 1 := by
    simpa [FreeGroup.coe_specialAutTwoToSL] using congrArg Subtype.val hf
  obtain ⟨u, hu⟩ := FreeGroup.abMatrixTwo_eq_one_iff.mp hab
  let y : O.AffineLiftSubgroup := O.innerAffineHom u⁻¹ * ⟨(φ, τ), hφτ⟩
  have hy_fst : y.1.1 = 1 := Subtype.ext <| by
    change MulAut.conj u⁻¹ * φ.1 = 1; rw [hu, ← map_mul, inv_mul_cancel, map_one]
  have hy_fst_val : y.1.1.1 = 1 := congrArg Subtype.val hy_fst
  have hy_aut : O.IsTranslationAut y.1.2 := by
    have hint : O.IsAffineIntertwining y.1.1.1 y.1.2 := y.2
    rwa [hy_fst_val, isAffineIntertwining_one_left_iff] at hint
  refine ⟨⟨y.1.2, (O.mem_autSubgroup_iff y.1.2).mpr hy_aut⟩, ?_⟩
  rw [autToAff_def]
  have hy_eq : (⟨(1, y.1.2), (O.mem_affineLiftSubgroup_iff (1, y.1.2)).mpr
      ((O.isAffineIntertwining_one_left_iff y.1.2).mpr hy_aut)⟩ : O.AffineLiftSubgroup) = y :=
    Subtype.ext (Prod.ext hy_fst.symm rfl)
  rw [hy_eq]; simp [y]

/-- **Right surjectivity of the Veech exact sequence**: `O.affDerivative.rangeRestrict` onto
`O.veechSubgroup` is surjective. -/
theorem surjective_affDerivative_rangeRestrict (O : Origami Sq) :
    Function.Surjective O.affDerivative.rangeRestrict :=
  O.affDerivative.rangeRestrict_surjective

/-- The Veech group of `Origami.trivial` is all of $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =] theorem veechSubgroup_trivial : trivial.veechSubgroup = ⊤ := by
  rw [eq_top_iff]; intro A hA
  obtain ⟨φ, rfl⟩ := FreeGroup.specialAutTwoToSL_surjective A
  rw [mem_veechSubgroup_iff_exists_lift]
  exact ⟨φ, 1, fun w s ↦ rfl, rfl⟩

/-- On the trivial one-square origami, `trivial.affDerivative` is bijective. -/
lemma affDerivative_trivial_bijective : Function.Bijective trivial.affDerivative := by
  refine ⟨?_, by rw [← MonoidHom.range_eq_top]; exact veechSubgroup_trivial⟩
  rw [← MonoidHom.ker_eq_bot_iff, ker_affDerivative_eq_range_autToAff, eq_bot_iff]
  rintro f ⟨τ, rfl⟩
  have hτ : τ = 1 := Subtype.ext (Equiv.ext fun ⟨⟩ ↦ rfl)
  rw [hτ, map_one]; exact Subgroup.one_mem ⊥

/-- Group isomorphism $D_E : \mathrm{Aff}(E) \simeq^* \mathrm{SL}_2(\mathbb{Z})$ on the trivial
one-square torus origami `Origami.trivial`. -/
noncomputable def affTrivialMulEquivSL :
    trivial.Aff ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  MulEquiv.ofBijective trivial.affDerivative affDerivative_trivial_bijective

/-- Definitional unfolding of `affTrivialMulEquivSL`. -/
lemma affTrivialMulEquivSL_def :
    affTrivialMulEquivSL =
      MulEquiv.ofBijective trivial.affDerivative affDerivative_trivial_bijective := rfl

/-- Applying `affTrivialMulEquivSL` coincides with `trivial.affDerivative`. -/
@[simp, grind =] lemma affTrivialMulEquivSL_apply (f : trivial.Aff) :
    affTrivialMulEquivSL f = trivial.affDerivative f := rfl

/-- Left-inverse cancellation of `affTrivialMulEquivSL.symm` with `trivial.affDerivative`. -/
@[simp, grind =] lemma affTrivialMulEquivSL_symm_affDerivative (f : trivial.Aff) :
    affTrivialMulEquivSL.symm (trivial.affDerivative f) = f :=
  affTrivialMulEquivSL.symm_apply_apply f

/-- Right-inverse cancellation of `trivial.affDerivative` with `affTrivialMulEquivSL.symm`. -/
@[simp, grind =]
lemma affDerivative_affTrivialMulEquivSL_symm (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trivial.affDerivative (affTrivialMulEquivSL.symm A) = A :=
  affTrivialMulEquivSL.apply_symm_apply A

end VeechExactSequence

/-! ### 3. Canonical Vertex Action of the Combinatorial Affine Group -/

section VertexAction

variable {Sq : Type*}

/-- Chosen conjugator $\gamma \in F_2$ satisfying $\varphi(c_0) = \gamma c_0 \gamma^{-1}$ for
$\varphi \in \mathrm{SAut}(F_2)$. -/
noncomputable def specialAutConjElem (φ : FreeGroup.specialAutTwo) : FreeGroup (Fin 2) :=
  Classical.choose (FreeGroup.exists_conj_cornerWordTwo φ.2)

/-- Definitional unfolding of `specialAutConjElem`. -/
lemma specialAutConjElem_def (φ : FreeGroup.specialAutTwo) :
    specialAutConjElem φ = Classical.choose (FreeGroup.exists_conj_cornerWordTwo φ.2) := rfl

/-- Specification of `specialAutConjElem`: $\varphi(c_0) = \gamma c_0 \gamma^{-1}$. -/
lemma specialAutConjElem_spec (φ : FreeGroup.specialAutTwo) :
    φ.1 FreeGroup.cornerWordTwo =
      specialAutConjElem φ * FreeGroup.cornerWordTwo * (specialAutConjElem φ)⁻¹ :=
  Classical.choose_spec (FreeGroup.exists_conj_cornerWordTwo φ.2)

private lemma freeMonodromyHom_inv_mul_comm_cornerPerm (O : Origami Sq) (g : O.AffineLiftSubgroup)
    {γ : FreeGroup (Fin 2)}
    (hγ : g.1.1.1 FreeGroup.cornerWordTwo = γ * FreeGroup.cornerWordTwo * γ⁻¹) (s : Sq) :
    O.freeMonodromyHom γ⁻¹ (g.1.2 (O.cornerPerm s)) =
      O.cornerPerm (O.freeMonodromyHom γ⁻¹ (g.1.2 s)) := by
  rw [← O.freeMonodromyHom_cornerWordTwo, g.2.map_freeMonodromyHom, hγ]
  have hmul : γ⁻¹ * (γ * FreeGroup.cornerWordTwo * γ⁻¹) = FreeGroup.cornerWordTwo * γ⁻¹ := by
    group
  rw [← Equiv.Perm.mul_apply, ← map_mul, hmul, map_mul, Equiv.Perm.mul_apply]

private lemma freeMonodromyHom_inv_mul_comm_cornerPerm_zpow (O : Origami Sq)
    (g : O.AffineLiftSubgroup) {γ : FreeGroup (Fin 2)}
    (hγ : g.1.1.1 FreeGroup.cornerWordTwo = γ * FreeGroup.cornerWordTwo * γ⁻¹) (k : ℤ) (s : Sq) :
    O.freeMonodromyHom γ⁻¹ (g.1.2 ((O.cornerPerm ^ k) s)) =
      (O.cornerPerm ^ k) (O.freeMonodromyHom γ⁻¹ (g.1.2 s)) := by
  let σ : Equiv.Perm Sq := O.freeMonodromyHom γ⁻¹ * g.1.2
  have hcomm : Commute σ O.cornerPerm :=
    Equiv.ext fun t ↦ freeMonodromyHom_inv_mul_comm_cornerPerm O g hγ t
  simpa [σ, Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp (hcomm.zpow_right k).eq s

private lemma vertexMk_freeMonodromyHom_inv_eq_of_conj (O : Origami Sq) (g : O.AffineLiftSubgroup)
    {γ₁ γ₂ : FreeGroup (Fin 2)}
    (hγ₁ : g.1.1.1 FreeGroup.cornerWordTwo = γ₁ * FreeGroup.cornerWordTwo * γ₁⁻¹)
    (hγ₂ : g.1.1.1 FreeGroup.cornerWordTwo = γ₂ * FreeGroup.cornerWordTwo * γ₂⁻¹) (s : Sq) :
    O.vertexMk (O.freeMonodromyHom γ₁⁻¹ (g.1.2 s)) =
      O.vertexMk (O.freeMonodromyHom γ₂⁻¹ (g.1.2 s)) := by
  have hcomm : Commute (γ₂⁻¹ * γ₁) FreeGroup.cornerWordTwo := by
    rw [commute_iff_eq]
    calc
      (γ₂⁻¹ * γ₁) * FreeGroup.cornerWordTwo =
          γ₂⁻¹ * (γ₁ * FreeGroup.cornerWordTwo * γ₁⁻¹) * γ₁ := by group
      _ = γ₂⁻¹ * (γ₂ * FreeGroup.cornerWordTwo * γ₂⁻¹) * γ₁ := by rw [hγ₁.symm.trans hγ₂]
      _ = FreeGroup.cornerWordTwo * (γ₂⁻¹ * γ₁) := by group
  obtain ⟨k, hk⟩ := FreeGroup.commute_cornerWordTwo_iff.mp hcomm
  have hγ_rel : γ₁⁻¹ = FreeGroup.cornerWordTwo ^ (-k) * γ₂⁻¹ := by
    have h1 : γ₁⁻¹ * γ₂ = FreeGroup.cornerWordTwo ^ (-k) := by
      rw [← inv_inv (γ₁⁻¹ * γ₂), show (γ₁⁻¹ * γ₂)⁻¹ = γ₂⁻¹ * γ₁ by group, ← hk, ← zpow_neg]
    calc
      γ₁⁻¹ = (γ₁⁻¹ * γ₂) * γ₂⁻¹ := by group
      _ = FreeGroup.cornerWordTwo ^ (-k) * γ₂⁻¹ := by rw [h1]
  rw [O.vertexMk_eq_iff]
  refine ⟨k, ?_⟩
  rw [hγ_rel, map_mul, map_zpow, O.freeMonodromyHom_cornerWordTwo, Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- Lift-level action map of `O.AffineLiftSubgroup` on `O.Vertices`. -/
noncomputable def affLiftVertexFun (O : Origami Sq) (g : O.AffineLiftSubgroup)
    (v : O.Vertices) : O.Vertices :=
  Quotient.liftOn v
    (fun s ↦ O.vertexMk (O.freeMonodromyHom (specialAutConjElem g.1.1)⁻¹ (g.1.2 s)))
    fun s₁ s₂ hrel ↦ by
      rcases (O.vertexMk_eq_iff s₁ s₂).mp (Quotient.sound hrel) with ⟨k, rfl⟩
      rw [freeMonodromyHom_inv_mul_comm_cornerPerm_zpow O g
        (specialAutConjElem_spec g.1.1) k s₁]
      exact (O.vertexMk_eq_iff _ _).mpr ⟨k, rfl⟩

/-- Definitional unfolding of `Origami.affLiftVertexFun`. -/
lemma affLiftVertexFun_def (O : Origami Sq) (g : O.AffineLiftSubgroup) (v : O.Vertices) :
    O.affLiftVertexFun g v =
      Quotient.liftOn v
        (fun s ↦ O.vertexMk (O.freeMonodromyHom (specialAutConjElem g.1.1)⁻¹ (g.1.2 s)))
        (fun s₁ s₂ hrel ↦ by
          rcases (O.vertexMk_eq_iff s₁ s₂).mp (Quotient.sound hrel) with ⟨k, rfl⟩
          rw [freeMonodromyHom_inv_mul_comm_cornerPerm_zpow O g
            (specialAutConjElem_spec g.1.1) k s₁]
          exact (O.vertexMk_eq_iff _ _).mpr ⟨k, rfl⟩) := rfl

/-- Evaluation of `O.affLiftVertexFun g` on a vertex class `O.vertexMk s`. -/
@[simp, grind =]
lemma affLiftVertexFun_vertexMk (O : Origami Sq) (g : O.AffineLiftSubgroup) (s : Sq) :
    O.affLiftVertexFun g (O.vertexMk s) =
      O.vertexMk (O.freeMonodromyHom (specialAutConjElem g.1.1)⁻¹ (g.1.2 s)) := rfl

private lemma affLiftVertexFun_vertexMk_of_conj (O : Origami Sq) (g : O.AffineLiftSubgroup)
    {γ : FreeGroup (Fin 2)}
    (hγ : g.1.1.1 FreeGroup.cornerWordTwo = γ * FreeGroup.cornerWordTwo * γ⁻¹) (s : Sq) :
    O.affLiftVertexFun g (O.vertexMk s) = O.vertexMk (O.freeMonodromyHom γ⁻¹ (g.1.2 s)) :=
  vertexMk_freeMonodromyHom_inv_eq_of_conj O g (specialAutConjElem_spec g.1.1) hγ s

/-- The identity lift $1 \in \widetilde{\mathrm{Aff}}(O)$ fixes every vertex under
`O.affLiftVertexFun`. -/
lemma affLiftVertexFun_one (O : Origami Sq) (v : O.Vertices) :
    O.affLiftVertexFun 1 v = v := by
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  rw [affLiftVertexFun_vertexMk_of_conj O 1 (γ := 1) (by simp)]; simp

/-- Multiplicativity of `O.affLiftVertexFun` under composition in `O.AffineLiftSubgroup`. -/
lemma affLiftVertexFun_mul (O : Origami Sq) (g₁ g₂ : O.AffineLiftSubgroup)
    (v : O.Vertices) :
    O.affLiftVertexFun (g₁ * g₂) v = O.affLiftVertexFun g₁ (O.affLiftVertexFun g₂ v) := by
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  set γ₁ := specialAutConjElem g₁.1.1
  set γ₂ := specialAutConjElem g₂.1.1
  have h₁₂ : (g₁ * g₂).1.1.1 FreeGroup.cornerWordTwo =
      (g₁.1.1.1 γ₂ * γ₁) * FreeGroup.cornerWordTwo * (g₁.1.1.1 γ₂ * γ₁)⁻¹ := by
    calc
      g₁.1.1.1 (g₂.1.1.1 FreeGroup.cornerWordTwo) =
          g₁.1.1.1 γ₂ * (γ₁ * FreeGroup.cornerWordTwo * γ₁⁻¹) * (g₁.1.1.1 γ₂)⁻¹ := by
        rw [specialAutConjElem_spec g₂.1.1, map_mul, map_mul, map_inv,
          specialAutConjElem_spec g₁.1.1]
      _ = (g₁.1.1.1 γ₂ * γ₁) * FreeGroup.cornerWordTwo * (g₁.1.1.1 γ₂ * γ₁)⁻¹ := by group
  rw [affLiftVertexFun_vertexMk_of_conj O (g₁ * g₂) h₁₂,
    affLiftVertexFun_vertexMk_of_conj O g₂ (specialAutConjElem_spec g₂.1.1),
    affLiftVertexFun_vertexMk_of_conj O g₁ (specialAutConjElem_spec g₁.1.1)]
  congr 1
  calc
    O.freeMonodromyHom (g₁.1.1.1 γ₂ * γ₁)⁻¹ ((g₁ * g₂).1.2 s) =
        O.freeMonodromyHom γ₁⁻¹ (O.freeMonodromyHom (g₁.1.1.1 γ₂⁻¹) (g₁.1.2 (g₂.1.2 s))) := by
      rw [mul_inv_rev, map_mul, map_inv g₁.1.1.1 γ₂]; rfl
    _ = O.freeMonodromyHom γ₁⁻¹ (g₁.1.2 (O.freeMonodromyHom γ₂⁻¹ (g₂.1.2 s))) := by
      rw [← g₁.2.map_freeMonodromyHom γ₂⁻¹ (g₂.1.2 s)]

/-- Lift-level vertex action homomorphism $\widetilde{\mathrm{Aff}}(O) \to^*
\mathrm{Sym}(V(O))$. -/
noncomputable def affLiftVertexHom (O : Origami Sq) :
    O.AffineLiftSubgroup →* Equiv.Perm O.Vertices where
  toFun g :=
    { toFun := O.affLiftVertexFun g
      invFun := O.affLiftVertexFun g⁻¹
      left_inv := fun v ↦ by rw [← affLiftVertexFun_mul, inv_mul_cancel, affLiftVertexFun_one]
      right_inv := fun v ↦ by rw [← affLiftVertexFun_mul, mul_inv_cancel, affLiftVertexFun_one] }
  map_one' := Equiv.ext (affLiftVertexFun_one O)
  map_mul' g₁ g₂ := Equiv.ext (affLiftVertexFun_mul O g₁ g₂)

/-- Definitional unfolding of `Origami.affLiftVertexHom`. -/
lemma affLiftVertexHom_def (O : Origami Sq) (g : O.AffineLiftSubgroup) :
    O.affLiftVertexHom g =
      { toFun := O.affLiftVertexFun g
        invFun := O.affLiftVertexFun g⁻¹
        left_inv := fun v ↦ by rw [← affLiftVertexFun_mul, inv_mul_cancel, affLiftVertexFun_one]
        right_inv := fun v ↦ by
          rw [← affLiftVertexFun_mul, mul_inv_cancel, affLiftVertexFun_one] } := rfl

/-- Evaluation of `O.affLiftVertexHom g` coincides with `O.affLiftVertexFun g`. -/
@[simp, grind =]
lemma affLiftVertexHom_apply (O : Origami Sq) (g : O.AffineLiftSubgroup) (v : O.Vertices) :
    O.affLiftVertexHom g v = O.affLiftVertexFun g v := rfl

/-- Every inner monodromy lift acts trivially on `O.Vertices`. -/
lemma affLiftVertexHom_innerAffineHom (O : Origami Sq) (u : FreeGroup (Fin 2)) :
    O.affLiftVertexHom (O.innerAffineHom u) = 1 := by
  ext v; obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  rw [affLiftVertexHom_apply, affLiftVertexFun_vertexMk_of_conj O (O.innerAffineHom u) (γ := u) rfl]
  change O.vertexMk (O.freeMonodromyHom u⁻¹ (O.freeMonodromyHom u s)) = O.vertexMk s
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

/-- Canonical vertex action homomorphism $\Psi_O : \mathrm{Aff}(O) \to^* \mathrm{Sym}(V(O))$
sending $\pi_{\mathrm{Aff}}(\varphi, \tau)$ (with $\varphi(c_0) = \gamma c_0 \gamma^{-1}$) to
$[s]_O \mapsto [\rho_O(\gamma^{-1})(\tau(s))]_O$. -/
noncomputable def affVertexHom (O : Origami Sq) : O.Aff →* Equiv.Perm O.Vertices :=
  O.affLift O.affLiftVertexHom O.affLiftVertexHom_innerAffineHom

/-- Definitional unfolding of `Origami.affVertexHom`. -/
lemma affVertexHom_def (O : Origami Sq) :
    O.affVertexHom = O.affLift O.affLiftVertexHom O.affLiftVertexHom_innerAffineHom := rfl

/-- Evaluation of `O.affVertexHom` on a quotient class `O.affMk g`. -/
@[simp, grind =] lemma affVertexHom_affMk (O : Origami Sq) (g : O.AffineLiftSubgroup) :
    O.affVertexHom (O.affMk g) = O.affLiftVertexHom g := rfl

/-- Explicit formula for `O.affVertexHom (O.affMk g) (O.vertexMk s)` using *any* conjugator
$\gamma \in F_2$ satisfying $\varphi(c_0) = \gamma c_0 \gamma^{-1}$. -/
theorem affVertexHom_affMk_vertexMk (O : Origami Sq) (g : O.AffineLiftSubgroup)
    {γ : FreeGroup (Fin 2)}
    (hγ : g.1.1.1 FreeGroup.cornerWordTwo = γ * FreeGroup.cornerWordTwo * γ⁻¹) (s : Sq) :
    O.affVertexHom (O.affMk g) (O.vertexMk s) =
      O.vertexMk (O.freeMonodromyHom γ⁻¹ (g.1.2 s)) :=
  affLiftVertexFun_vertexMk_of_conj O g hγ s

/-- On a translation automorphism $\tau \in \mathrm{Aut}(O)$, `O.affVertexHom (O.autToAff τ)` maps
`[s]_O` to `[τ s]_O`. -/
@[simp, grind =]
theorem affVertexHom_autToAff_vertexMk (O : Origami Sq) (τ : O.autSubgroup) (s : Sq) :
    O.affVertexHom (O.autToAff τ) (O.vertexMk s) = O.vertexMk (τ.1 s) := by
  rw [autToAff_def, O.affVertexHom_affMk_vertexMk _ (γ := 1) (by simp), inv_one, map_one,
    Equiv.Perm.one_apply]

/-- Compatibility $\Psi_O(j_O(\tau)) = \tau_*$ between `O.affVertexHom` and the covering vertex
map `τ.2.vertexMap` of $\tau \in \mathrm{Aut}(O)$. -/
theorem affVertexHom_autToAff (O : Origami Sq) (τ : O.autSubgroup) (v : O.Vertices) :
    O.affVertexHom (O.autToAff τ) v =
      (O.isTranslationAut_def τ.1 ▸ (O.mem_autSubgroup_iff τ.1).mp τ.2).vertexMap v := by
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  rw [O.affVertexHom_autToAff_vertexMk, IsCovering.vertexMap_vertexMk]

/-- Invariance $e_O(\Psi_O(f)(v)) = e_O(v)$ of vertex ramification indices under `O.affVertexHom`.
-/
@[simp, grind =]
theorem vertexRamification_affVertexHom (O : Origami Sq) (f : O.Aff) (v : O.Vertices) :
    O.vertexRamification (O.affVertexHom f v) = O.vertexRamification v := by
  induction f using aff_induction_on with | hm g =>
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  set γ := specialAutConjElem g.1.1
  rw [O.affVertexHom_affMk_vertexMk g (specialAutConjElem_spec g.1.1), vertexRamification_vertexMk,
    vertexRamification_vertexMk]
  let σ : Equiv.Perm Sq := O.freeMonodromyHom γ⁻¹ * g.1.2
  have hcomm : Commute σ O.cornerPerm :=
    Equiv.ext fun t ↦ freeMonodromyHom_inv_mul_comm_cornerPerm O g (specialAutConjElem_spec g.1.1) t
  have hzpow : ∀ k : ℤ, (O.cornerPerm ^ k) (σ s) = σ ((O.cornerPerm ^ k) s) := fun k ↦
    Equiv.Perm.ext_iff.mp (hcomm.zpow_right k).symm.eq s
  change Function.minimalPeriod O.cornerPerm (σ s) = Function.minimalPeriod O.cornerPerm s
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.natCast_dvd_natCast, O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq, hzpow, zpow_natCast,
      O.cornerPerm.pow_minimalPeriod]
  · rw [← Int.natCast_dvd_natCast, O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq]
    exact σ.injective ((hzpow _).symm.trans
      (by rw [zpow_natCast, O.cornerPerm.pow_minimalPeriod]))

/-- Invariance $k_O(\Psi_O(f)(v)) = k_O(v)$ of Abelian differential zero orders under
`O.affVertexHom`. -/
@[simp, grind =]
theorem vertexZeroOrder_affVertexHom (O : Origami Sq) (f : O.Aff) (v : O.Vertices) :
    O.vertexZeroOrder (O.affVertexHom f v) = O.vertexZeroOrder v := by
  rw [vertexZeroOrder_def, vertexZeroOrder_def, O.vertexRamification_affVertexHom]

end VertexAction

end Origami

end Dynamics
