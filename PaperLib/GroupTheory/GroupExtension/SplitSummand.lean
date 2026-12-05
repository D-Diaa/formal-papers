module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Split Exact Sequences, Dual-Family Direct Summands, and Signed Root-Basis Actions

Domain-agnostic (under standard Lean axioms) infrastructure for splitting exact sequences into
direct
products,
detecting free abelian direct summands via dual families, and constructing equivariant signed
permutation actions on free abelian groups supported on positive root half-systems:

1. **Split Exact Sequences**: Right-inverse splittings yield `MonoidHom.prodKerEquivOfSection`
   and `AddMonoidHom.prodKerEquivOfSection`. Left-split exact sequences $1 \to A \xrightarrow{f} G
   \xrightarrow{g} B \to 1$ with retraction $t : G \to A$ yield injectivity of $f$,
   `MonoidHom.kerEquivOfMulExactOfRetraction`, `MonoidHom.prodExactEquivOfRetraction`, and
   additive counterparts `AddMonoidHom.kerEquivOfExactOfRetraction` and
   `AddMonoidHom.prodExactEquivOfRetraction`.
2. **Dual-Family Free Summands**: Given $\varphi : G \to+ (\iota \to_0 \mathbb{Z})$ and $h$ with
   $\varphi(h(j)) = e_j$, `AddMonoidHom.sectionOfDualFamily` gives an injective right inverse,
   surjectivity of $\varphi$, and `AddMonoidHom.prodKerEquivOfDualFamily` (plus multiplicative
   `MonoidHom.prodKerEquivOfDualFamily` and countably infinite `Finsupp.domCongrNat` versions).
3. **Equivariant Signed Root-Basis Actions**: Given an involution $\nu$ on $\Delta$, positive
   half-system $P$, and commuting $\Gamma$-action, `Finsupp.signedRootDistribMulAction` extends
   the signed generator action on $P \to_0 M$, and `Finsupp.signedRootEval_smul` /
   `Finsupp.signedRootEvalMul_smul` give equivariance criteria.
4. **Positive and Negative Witnesses**: Nontrivial dual-family splitting, non-splitting of
   $\mathbb{Z} \to^+ \mathbb{Z}/2\mathbb{Z}$, equivariant action of $\mathbb{Z}^\times$ on
   $\mathrm{Bool}$, and failure of equivariance without covariance.

## Main declarations

* `MonoidHom.prodKerEquivOfSection`, `AddMonoidHom.prodKerEquivOfSection`
* `MonoidHom.injective_of_retraction`, `AddMonoidHom.injective_of_retraction`
* `MonoidHom.kerEquivOfMulExactOfRetraction`, `AddMonoidHom.kerEquivOfExactOfRetraction`
* `MonoidHom.prodExactEquivOfRetraction`, `AddMonoidHom.prodExactEquivOfRetraction`
* `AddMonoidHom.sectionOfDualFamily`, `AddMonoidHom.surjective_of_dualFamily`,
  `AddMonoidHom.prodKerEquivOfDualFamily`, `AddMonoidHom.prodKerEquivOfDualFamilyNat`
* `MonoidHom.sectionOfDualFamily`, `MonoidHom.surjective_of_dualFamily`,
  `MonoidHom.prodKerEquivOfDualFamily`, `MonoidHom.prodKerEquivOfDualFamilyNat`
* `Finsupp.domCongrNat`, `Finsupp.signedRootEnd`, `Finsupp.signedRootHom`,
  `Finsupp.signedRootDistribMulAction`, `Finsupp.signedRootEval`, `Finsupp.signedRootEval_smul`,
  `Finsupp.signedRootEvalMul`, `Finsupp.signedRootEvalMul_smul`

## Source correspondence

* `sec:split-summand-root-action` — Subsection overview.
* `thm:split-exact-product-kernel` — `MonoidHom.prodKerEquivOfSection`,
  `AddMonoidHom.prodKerEquivOfSection`, `MonoidHom.injective_of_retraction`,
  `AddMonoidHom.injective_of_retraction`, `MonoidHom.kerEquivOfMulExactOfRetraction`,
  `AddMonoidHom.kerEquivOfExactOfRetraction`, `MonoidHom.prodExactEquivOfRetraction`,
  `AddMonoidHom.prodExactEquivOfRetraction`,
  `MonoidHom.prodKerEquivOfSection_trans_kerEquivOfMulExact`,
  `AddMonoidHom.prodKerEquivOfSection_trans_kerEquivOfExact`.
* `prop:dual-family-free-summand` — `AddMonoidHom.dualFamily_eq_single_of_ite`,
  `AddMonoidHom.sectionOfDualFamily`, `AddMonoidHom.comp_sectionOfDualFamily`,
  `AddMonoidHom.surjective_of_dualFamily`, `AddMonoidHom.sectionOfDualFamily_injective`,
  `AddMonoidHom.prodKerEquivOfDualFamily`, `MonoidHom.sectionOfDualFamily`,
  `MonoidHom.comp_sectionOfDualFamily`, `MonoidHom.surjective_of_dualFamily`,
  `MonoidHom.sectionOfDualFamily_injective`, `MonoidHom.prodKerEquivOfDualFamily`,
  `Finsupp.domCongrNat`, `AddMonoidHom.prodKerEquivOfDualFamilyNat`,
  `MonoidHom.prodKerEquivOfDualFamilyNat`.
* `def:signed-root-basis-action` — `Finsupp.signedRootSingleHom`, `Finsupp.signedRootEnd`,
  `Finsupp.signedRootHom`, `Finsupp.signedRootSMul`, `Finsupp.signedRootDistribMulAction`,
  `Finsupp.signedRootMulDistribMulAction`, `Finsupp.signedRootEval`, `Finsupp.signedRootEvalMul`,
  `Finsupp.signedRootEval_apply`, `Finsupp.signedRootEvalMul_apply`.
* `thm:signed-root-action-equivariance` — `Finsupp.isSignedHalfSystem_iff_xor`,
  `Finsupp.signedRootEnd_one`, `Finsupp.signedRootEnd_mul`, `Finsupp.signedRootEnd_apply_pos`,
  `Finsupp.signedRootEnd_apply_neg`, `Finsupp.signedRootEval_smul`,
  `Finsupp.signedRootEvalMul_smul`.
* `lem:split-summand-witnesses` — `AddMonoidHom.exists_prodKerEquivOfDualFamilyNat_nontrivial`,
  `AddMonoidHom.not_exists_section_intCast_zmod_two`,
  `MonoidHom.not_exists_section_intCast_zmod_two`,
  `Finsupp.exists_signedRootEval_equivariant_nontrivial`,
  `Finsupp.exists_signedRootEval_not_equivariant_of_not_covariant`.
-/

@[expose] public section

namespace MonoidHom

section SectionSplitting

variable {G Q : Type*} [CommGroup G] [Group Q]

/-- Given a commutative group $G$, a group $Q$, and homomorphisms $\varphi : G \to^* Q$ and
$s : Q \to^* G$ with $\varphi \circ s = \mathrm{id}_Q$, build
$G \simeq^* Q \times \ker(\varphi)$. -/
@[to_additive prodKerEquivOfSection
/-- Given an additive commutative group $G$, an additive group $Q$, and homomorphisms
$\varphi : G \to^+ Q$ and $s : Q \to^+ G$ with $\varphi \circ s = \mathrm{id}_Q$, build
$G \simeq^+ Q \times \ker(\varphi)$. -/]
def prodKerEquivOfSection (φ : G →* Q) (s : Q →* G) (hs : φ.comp s = MonoidHom.id Q) :
    G ≃* Q × φ.ker where
  toFun g := (φ g, ⟨g * (s (φ g))⁻¹, by
    rw [mem_ker, map_mul, map_inv, ← comp_apply, hs, id_apply, mul_inv_cancel]⟩)
  invFun p := s p.1 * p.2.1
  left_inv g := by simp
  right_inv := by
    rintro ⟨q, k, hk⟩
    have hq : φ (s q) = q := DFunLike.congr_fun hs q
    have hk' : φ k = 1 := mem_ker.mp hk
    ext <;> simp [map_mul, hq, hk']
  map_mul' g₁ g₂ := by
    ext; · simp [map_mul]
    simp only [map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _

@[to_additive prodKerEquivOfSection_def]
theorem prodKerEquivOfSection_def (φ : G →* Q) (s : Q →* G) (hs : φ.comp s = MonoidHom.id Q) :
    (prodKerEquivOfSection φ s hs : G → Q × φ.ker) = fun g ↦ (φ g, ⟨g * (s (φ g))⁻¹, by
      rw [mem_ker, map_mul, map_inv, ← comp_apply, hs, id_apply, mul_inv_cancel]⟩) := rfl

@[to_additive (attr := simp, grind =) prodKerEquivOfSection_apply]
theorem prodKerEquivOfSection_apply (φ : G →* Q) (s : Q →* G) (hs : φ.comp s = MonoidHom.id Q)
    (g : G) : prodKerEquivOfSection φ s hs g = (φ g, ⟨g * (s (φ g))⁻¹, by
      rw [mem_ker, map_mul, map_inv, ← comp_apply, hs, id_apply, mul_inv_cancel]⟩) := rfl

@[to_additive (attr := simp, grind =) prodKerEquivOfSection_symm_apply]
theorem prodKerEquivOfSection_symm_apply (φ : G →* Q) (s : Q →* G) (hs : φ.comp s = MonoidHom.id Q)
    (p : Q × φ.ker) : (prodKerEquivOfSection φ s hs).symm p = s p.1 * p.2.1 := rfl

/-- Composing `MonoidHom.prodKerEquivOfSection` with the first projection recovers $\varphi$. -/
@[to_additive fst_comp_prodKerEquivOfSection
/-- Composing `AddMonoidHom.prodKerEquivOfSection` with the first projection recovers $\varphi$. -/]
theorem fst_comp_prodKerEquivOfSection (φ : G →* Q) (s : Q →* G) (hs : φ.comp s = MonoidHom.id Q) :
    (MonoidHom.fst Q φ.ker).comp (prodKerEquivOfSection φ s hs).toMonoidHom = φ := by ext g; simp

/-- Composing the inverse of `MonoidHom.prodKerEquivOfSection` with `MonoidHom.inl` gives $s$. -/
@[to_additive prodKerEquivOfSection_symm_comp_inl
/-- Composing the inverse of `AddMonoidHom.prodKerEquivOfSection` with `AddMonoidHom.inl` gives
$s$. -/]
theorem prodKerEquivOfSection_symm_comp_inl (φ : G →* Q) (s : Q →* G)
    (hs : φ.comp s = MonoidHom.id Q) :
    (prodKerEquivOfSection φ s hs).symm.toMonoidHom.comp (MonoidHom.inl Q φ.ker) = s := by
  ext q; simp

/-- Composing the inverse of `MonoidHom.prodKerEquivOfSection` with `MonoidHom.inr` recovers
$\ker(\varphi) \hookrightarrow G$. -/
@[to_additive prodKerEquivOfSection_symm_comp_inr
/-- Composing the inverse of `AddMonoidHom.prodKerEquivOfSection` with `AddMonoidHom.inr`
recovers $\ker(\varphi) \hookrightarrow G$. -/]
theorem prodKerEquivOfSection_symm_comp_inr (φ : G →* Q) (s : Q →* G)
    (hs : φ.comp s = MonoidHom.id Q) :
    (prodKerEquivOfSection φ s hs).symm.toMonoidHom.comp (MonoidHom.inr Q φ.ker) =
      φ.ker.subtype := by ext ⟨k, hk⟩; simp

end SectionSplitting

section ExactRetractionSplitting

variable {A G B : Type*} [Group A] [Group G] [Group B]

/-- Any $f : A \to^* G$ with a retraction $t : G \to^* A$ ($t \circ f = \mathrm{id}_A$) is
injective. -/
@[to_additive
/-- Any $f : A \to^+ G$ with a retraction $t : G \to^+ A$ ($t \circ f = \mathrm{id}_A$) is
injective. -/]
theorem injective_of_retraction {f : A →* G} (t : G →* A) (ht : t.comp f = MonoidHom.id A) :
    Function.Injective f := Function.LeftInverse.injective (DFunLike.congr_fun ht)

/-- Given an exact pair $A \xrightarrow{f} G \xrightarrow{g} B$ with $g$ surjective and
retraction $t : G \to^* A$ ($t \circ f = \mathrm{id}_A$), restricting $g$ to $\ker(t)$ yields
$\ker(t) \simeq^* B$. -/
@[to_additive
/-- Given an exact pair $A \xrightarrow{f} G \xrightarrow{g} B$ with $g$ surjective and
retraction $t : G \to^+ A$ ($t \circ f = \mathrm{id}_A$), restricting $g$ to $\ker(t)$ yields
$\ker(t) \simeq^+ B$. -/]
noncomputable def kerEquivOfMulExactOfRetraction (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g)
    (ht : t.comp f = MonoidHom.id A) : t.ker ≃* B := by
  have htf : ∀ a : A, t (f a) = a := DFunLike.congr_fun ht
  refine MulEquiv.ofBijective (g.comp t.ker.subtype) ⟨?_, ?_⟩
  · rw [← ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, hx⟩ hx'
    rw [mem_ker, comp_apply, Subgroup.coe_subtype, hex] at hx'
    obtain ⟨a, rfl⟩ := hx'
    have ha : a = 1 := by simpa [htf a] using mem_ker.mp hx
    subst ha; simp
  · intro b
    obtain ⟨y, rfl⟩ := hg b
    exact ⟨⟨y * (f (t y))⁻¹, by rw [mem_ker, map_mul, map_inv, htf, mul_inv_cancel]⟩,
      by simp [hex.apply_apply_eq_one]⟩

@[to_additive]
theorem kerEquivOfMulExactOfRetraction_def (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A) :
    (kerEquivOfMulExactOfRetraction f g t hex hg ht : t.ker →* B) = g.comp t.ker.subtype := rfl

@[to_additive (attr := simp, grind =)]
theorem kerEquivOfMulExactOfRetraction_apply (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (x : t.ker) : kerEquivOfMulExactOfRetraction f g t hex hg ht x = g x.1 := rfl

@[to_additive (attr := simp, grind =)]
theorem map_kerEquivOfMulExactOfRetraction_symm (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (b : B) : g ((kerEquivOfMulExactOfRetraction f g t hex hg ht).symm b).1 = b :=
  (kerEquivOfMulExactOfRetraction f g t hex hg ht).apply_symm_apply b

@[to_additive (attr := simp)]
theorem retraction_kerEquivOfMulExactOfRetraction_symm (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (b : B) : t ((kerEquivOfMulExactOfRetraction f g t hex hg ht).symm b).1 = 1 :=
  mem_ker.mp ((kerEquivOfMulExactOfRetraction f g t hex hg ht).symm b).2

/-- Given an exact pair $A \xrightarrow{f} G \xrightarrow{g} B$ with $g$ surjective and
retraction $t : G \to^* A$ ($t \circ f = \mathrm{id}_A$), $(t, g)$ gives $G \simeq^* A \times B$.
-/
@[to_additive prodExactEquivOfRetraction
/-- Given an exact pair $A \xrightarrow{f} G \xrightarrow{g} B$ with $g$ surjective and
retraction $t : G \to^+ A$ ($t \circ f = \mathrm{id}_A$), $(t, g)$ gives $G \simeq^+ A \times B$.
-/]
noncomputable def prodExactEquivOfRetraction (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g)
    (ht : t.comp f = MonoidHom.id A) : G ≃* A × B := by
  have htf : ∀ a : A, t (f a) = a := DFunLike.congr_fun ht
  refine MulEquiv.ofBijective (t.prod g) ⟨?_, ?_⟩
  · rw [← ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [mem_ker, prod_apply, Prod.ext_iff] at hx
    obtain ⟨a, rfl⟩ := (hex x).mp hx.2
    have ha : a = 1 := by simpa [htf a] using hx.1
    subst ha; simp
  · rintro ⟨a, b⟩
    obtain ⟨y, rfl⟩ := hg b
    exact ⟨f a * (y * (f (t y))⁻¹), by ext <;> simp [htf, hex.apply_apply_eq_one]⟩

@[to_additive prodExactEquivOfRetraction_def]
theorem prodExactEquivOfRetraction_def (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A) :
    (prodExactEquivOfRetraction f g t hex hg ht : G →* A × B) = t.prod g := rfl

@[to_additive (attr := simp, grind =) prodExactEquivOfRetraction_apply]
theorem prodExactEquivOfRetraction_apply (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (x : G) : prodExactEquivOfRetraction f g t hex hg ht x = (t x, g x) := rfl

@[to_additive (attr := simp) fst_prodExactEquivOfRetraction_symm]
theorem fst_prodExactEquivOfRetraction_symm (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (a : A) (b : B) : t ((prodExactEquivOfRetraction f g t hex hg ht).symm (a, b)) = a :=
  congrArg Prod.fst ((prodExactEquivOfRetraction f g t hex hg ht).apply_symm_apply (a, b))

@[to_additive (attr := simp) snd_prodExactEquivOfRetraction_symm]
theorem snd_prodExactEquivOfRetraction_symm (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (a : A) (b : B) : g ((prodExactEquivOfRetraction f g t hex hg ht).symm (a, b)) = b :=
  congrArg Prod.snd ((prodExactEquivOfRetraction f g t hex hg ht).apply_symm_apply (a, b))

@[to_additive (attr := simp) prodExactEquivOfRetraction_symm_inl]
theorem prodExactEquivOfRetraction_symm_inl (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (a : A) : (prodExactEquivOfRetraction f g t hex hg ht).symm (a, 1) = f a := by
  have htf : t (f a) = a := DFunLike.congr_fun ht a
  apply (prodExactEquivOfRetraction f g t hex hg ht).injective
  simp [htf, hex.apply_apply_eq_one]

@[to_additive prodExactEquivOfRetraction_symm_inr]
theorem prodExactEquivOfRetraction_symm_inr (f : A →* G) (g : G →* B) (t : G →* A)
    (hex : Function.MulExact f g) (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A)
    (b : B) : (prodExactEquivOfRetraction f g t hex hg ht).symm (1, b) =
      ((kerEquivOfMulExactOfRetraction f g t hex hg ht).symm b).1 := by
  apply (prodExactEquivOfRetraction f g t hex hg ht).injective; simp

end ExactRetractionSplitting

section CommExactCompatibility

/-- For commutative $G$, composing `MonoidHom.prodKerEquivOfSection` with
`MonoidHom.kerEquivOfMulExactOfRetraction` recovers `MonoidHom.prodExactEquivOfRetraction`. -/
@[to_additive prodKerEquivOfSection_trans_kerEquivOfExact
/-- For additive commutative $G$, composing `AddMonoidHom.prodKerEquivOfSection` with
`AddMonoidHom.kerEquivOfExactOfRetraction` recovers
`AddMonoidHom.prodExactEquivOfRetraction`. -/]
theorem prodKerEquivOfSection_trans_kerEquivOfMulExact
    {A G B : Type*} [CommGroup A] [CommGroup G] [CommGroup B]
    (f : A →* G) (g : G →* B) (t : G →* A) (hex : Function.MulExact f g)
    (hg : Function.Surjective g) (ht : t.comp f = MonoidHom.id A) :
    (prodKerEquivOfSection t f ht).trans
        ((MulEquiv.refl A).prodCongr (kerEquivOfMulExactOfRetraction f g t hex hg ht)) =
      prodExactEquivOfRetraction f g t hex hg ht := by
  ext x; · rfl
  simp [MulEquiv.prodCongr, hex.apply_apply_eq_one]

end CommExactCompatibility

end MonoidHom

namespace Finsupp

/-- For any countably infinite type $\iota$ and additive commutative monoid $M$,
$(\iota \to_0 M) \simeq^+ (\mathbb{N} \to_0 M)$. -/
noncomputable def domCongrNat (ι M : Type*) [Countable ι] [Infinite ι] [AddCommMonoid M] :
    (ι →₀ M) ≃+ (ℕ →₀ M) :=
  Finsupp.domCongr (Classical.choice (nonempty_equiv_of_countable (α := ι) (β := ℕ)))

end Finsupp

namespace AddMonoidHom

section DualFamily

variable {ι G : Type*} [AddCommGroup G]

/-- Convert $\varphi(h(j))(i) = \delta_{ij}$ into $\varphi(h(j)) = e_j$. -/
theorem dualFamily_eq_single_of_ite [DecidableEq ι] (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ i j, φ (h j) i = if i = j then 1 else 0) (j : ι) :
    φ (h j) = Finsupp.single j 1 := by
  ext i; rw [hdual i j, Finsupp.single_apply]; simp [eq_comm]

/-- Canonical section $(\iota \to_0 \mathbb{Z}) \to^+ G$ sending $e_j \mapsto h(j)$. -/
noncomputable def sectionOfDualFamily (h : ι → G) : (ι →₀ ℤ) →+ G :=
  Finsupp.liftAddHom (fun j ↦ zmultiplesHom G (h j))

theorem sectionOfDualFamily_def (h : ι → G) :
    sectionOfDualFamily h = Finsupp.liftAddHom (fun j ↦ zmultiplesHom G (h j)) := rfl

@[simp, grind =]
theorem sectionOfDualFamily_single (h : ι → G) (j : ι) (n : ℤ) :
    sectionOfDualFamily h (Finsupp.single j n) = n • h j := by simp [sectionOfDualFamily]

theorem sectionOfDualFamily_single_one (h : ι → G) (j : ι) :
    sectionOfDualFamily h (Finsupp.single j 1) = h j := by simp

/-- A dual family $h : \iota \to G$ with $\varphi(h(j)) = e_j$ makes
`AddMonoidHom.sectionOfDualFamily h` a right inverse of $\varphi$. -/
theorem comp_sectionOfDualFamily (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) :
    φ.comp (sectionOfDualFamily h) = AddMonoidHom.id (ι →₀ ℤ) := by
  apply Finsupp.addHom_ext; intro j n
  simp only [comp_apply, sectionOfDualFamily_single, map_zsmul, hdual j, id_apply]
  rw [show Finsupp.single j (1 : ℤ) = Finsupp.singleAddHom j 1 from rfl, ← map_zsmul,
    smul_eq_mul, mul_one]; rfl

/-- A homomorphism $\varphi : G \to^+ (\iota \to_0 \mathbb{Z})$ with a dual family is surjective.
-/
theorem surjective_of_dualFamily (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) : Function.Surjective φ :=
  fun x ↦ ⟨sectionOfDualFamily h x, DFunLike.congr_fun (comp_sectionOfDualFamily φ h hdual) x⟩

/-- The canonical section `AddMonoidHom.sectionOfDualFamily` of a dual family is injective. -/
theorem sectionOfDualFamily_injective (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) : Function.Injective (sectionOfDualFamily h) :=
  Function.LeftInverse.injective (DFunLike.congr_fun (comp_sectionOfDualFamily φ h hdual))

/-- Direct-summand splitting $G \simeq^+ (\iota \to_0 \mathbb{Z}) \times \ker(\varphi)$ induced
by $\varphi$ and a dual family $h : \iota \to G$. -/
noncomputable def prodKerEquivOfDualFamily (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) : G ≃+ (ι →₀ ℤ) × φ.ker :=
  prodKerEquivOfSection φ (sectionOfDualFamily h) (comp_sectionOfDualFamily φ h hdual)

theorem prodKerEquivOfDualFamily_def (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) : prodKerEquivOfDualFamily φ h hdual =
      prodKerEquivOfSection φ (sectionOfDualFamily h) (comp_sectionOfDualFamily φ h hdual) := rfl

@[simp, grind =]
theorem prodKerEquivOfDualFamily_apply (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) (g : G) :
    prodKerEquivOfDualFamily φ h hdual g = (φ g, ⟨g - sectionOfDualFamily h (φ g), by
      rw [mem_ker, map_sub, ← comp_apply, comp_sectionOfDualFamily φ h hdual, id_apply,
        sub_self]⟩) := by ext <;> simp [prodKerEquivOfDualFamily_def, sub_eq_add_neg]

@[simp, grind =]
theorem prodKerEquivOfDualFamily_symm_apply (φ : G →+ (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Finsupp.single j 1) (p : (ι →₀ ℤ) × φ.ker) :
    (prodKerEquivOfDualFamily φ h hdual).symm p = sectionOfDualFamily h p.1 + p.2.1 := rfl

/-- When $\iota$ is countably infinite, $\varphi : G \to^+ (\iota \to_0 \mathbb{Z})$ with a dual
family splits $\mathbb{N} \to_0 \mathbb{Z}$ as a direct summand of $G$. -/
noncomputable def prodKerEquivOfDualFamilyNat [Countable ι] [Infinite ι] (φ : G →+ (ι →₀ ℤ))
    (h : ι → G) (hdual : ∀ j, φ (h j) = Finsupp.single j 1) : G ≃+ (ℕ →₀ ℤ) × φ.ker :=
  (prodKerEquivOfDualFamily φ h hdual).trans
    ((Finsupp.domCongrNat ι ℤ).prodCongr (AddEquiv.refl φ.ker))

end DualFamily
end AddMonoidHom

namespace MonoidHom
section DualFamily
variable {ι G : Type*} [CommGroup G]

/-- Canonical multiplicative section $\mathrm{Multiplicative}(\iota \to_0 \mathbb{Z}) \to^* G$
sending $\mathrm{ofAdd}(e_j)$ to $h(j)$. -/
noncomputable def sectionOfDualFamily (h : ι → G) : Multiplicative (ι →₀ ℤ) →* G :=
  AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun j ↦ zmultiplesHom (Additive G) (Additive.ofMul (h j)))

theorem sectionOfDualFamily_def (h : ι → G) :
    sectionOfDualFamily h = AddMonoidHom.toMultiplicativeLeft
      (Finsupp.liftAddHom fun j ↦ zmultiplesHom (Additive G) (Additive.ofMul (h j))) := rfl

@[simp, grind =]
theorem sectionOfDualFamily_ofAdd_single (h : ι → G) (j : ι) (n : ℤ) :
    sectionOfDualFamily h (Multiplicative.ofAdd (Finsupp.single j n)) = h j ^ n := by
  simp [sectionOfDualFamily]

theorem sectionOfDualFamily_ofAdd_single_one (h : ι → G) (j : ι) :
    sectionOfDualFamily h (Multiplicative.ofAdd (Finsupp.single j 1)) = h j := by simp

/-- A dual family $h : \iota \to G$ with $\varphi(h(j)) = \mathrm{ofAdd}(e_j)$ makes
`MonoidHom.sectionOfDualFamily h` a right inverse of $\varphi$. -/
theorem comp_sectionOfDualFamily (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    φ.comp (sectionOfDualFamily h) = MonoidHom.id (Multiplicative (ι →₀ ℤ)) := by
  apply Multiplicative.monoidHom_ext; apply Finsupp.addHom_ext; intro j n
  simp only [coe_toAdditiveRight, Function.comp_apply, comp_apply,
    sectionOfDualFamily_ofAdd_single, map_zpow, hdual j, id_apply]
  rw [← ofAdd_zsmul]; congr 1
  rw [show Finsupp.single j (1 : ℤ) = Finsupp.singleAddHom j 1 from rfl, ← map_zsmul,
    smul_eq_mul, mul_one]; rfl

/-- A homomorphism $\varphi : G \to^* \mathrm{Multiplicative}(\iota \to_0 \mathbb{Z})$ admitting a
dual family is surjective. -/
theorem surjective_of_dualFamily (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    Function.Surjective φ :=
  fun x ↦ ⟨sectionOfDualFamily h x, DFunLike.congr_fun (comp_sectionOfDualFamily φ h hdual) x⟩

/-- The canonical section `MonoidHom.sectionOfDualFamily` of a dual family is injective. -/
theorem sectionOfDualFamily_injective (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    Function.Injective (sectionOfDualFamily h) :=
  Function.LeftInverse.injective (DFunLike.congr_fun (comp_sectionOfDualFamily φ h hdual))

/-- Direct-product splitting
$G \simeq^* \mathrm{Multiplicative}(\iota \to_0 \mathbb{Z}) \times \ker(\varphi)$ induced by
$\varphi$ and a dual family $h : \iota \to G$. -/
noncomputable def prodKerEquivOfDualFamily (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    G ≃* Multiplicative (ι →₀ ℤ) × φ.ker :=
  prodKerEquivOfSection φ (sectionOfDualFamily h) (comp_sectionOfDualFamily φ h hdual)

theorem prodKerEquivOfDualFamily_def (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    prodKerEquivOfDualFamily φ h hdual =
      prodKerEquivOfSection φ (sectionOfDualFamily h) (comp_sectionOfDualFamily φ h hdual) := rfl

@[simp, grind =]
theorem prodKerEquivOfDualFamily_apply (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) (g : G) :
    prodKerEquivOfDualFamily φ h hdual g = (φ g, ⟨g * (sectionOfDualFamily h (φ g))⁻¹, by
      rw [mem_ker, map_mul, map_inv, ← comp_apply, comp_sectionOfDualFamily φ h hdual, id_apply,
        mul_inv_cancel]⟩) := rfl

@[simp, grind =]
theorem prodKerEquivOfDualFamily_symm_apply (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1))
    (p : Multiplicative (ι →₀ ℤ) × φ.ker) :
    (prodKerEquivOfDualFamily φ h hdual).symm p = sectionOfDualFamily h p.1 * p.2.1 := rfl

/-- When $\iota$ is countably infinite, $\varphi : G \to^* \mathrm{Multiplicative}(\iota \to_0
\mathbb{Z})$ with a dual family splits $\mathrm{Multiplicative}(\mathbb{N} \to_0 \mathbb{Z})$ as
a direct factor of $G$. -/
noncomputable def prodKerEquivOfDualFamilyNat [Countable ι] [Infinite ι]
    (φ : G →* Multiplicative (ι →₀ ℤ)) (h : ι → G)
    (hdual : ∀ j, φ (h j) = Multiplicative.ofAdd (Finsupp.single j 1)) :
    G ≃* Multiplicative (ℕ →₀ ℤ) × φ.ker :=
  (prodKerEquivOfDualFamily φ h hdual).trans
    ((AddEquiv.toMultiplicative (Finsupp.domCongrNat ι ℤ)).prodCongr (MulEquiv.refl φ.ker))

end DualFamily
end MonoidHom

namespace Finsupp
section SignedRootAction
variable {Δ Γ M : Type*}

/-- Equivalence between $\nu(\alpha) \in P \iff \alpha \notin P$ and
`Xor (α ∈ P) (ν(α) ∈ P)`. -/
theorem isSignedHalfSystem_iff_xor (neg : Δ → Δ) (pos : Set Δ) :
    (∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) ↔ ∀ α : Δ, Xor (α ∈ pos) (neg α ∈ pos) := by
  refine ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩
  · by_cases hα : α ∈ pos
    · exact Or.inl ⟨hα, (h α).not.mpr (not_not.mpr hα)⟩
    · exact Or.inr ⟨(h α).mpr hα, hα⟩
  · rcases h α with ⟨hα, hn⟩ | ⟨hn, hα⟩
    · exact ⟨fun h' ↦ (hn h').elim, fun h' ↦ (h' hα).elim⟩
    · exact ⟨fun _ ↦ hα, fun _ ↦ hn⟩

section MonoidAction
variable [Monoid Γ] [MulAction Γ Δ] [AddCommGroup M]

/-- Signed generator homomorphism on $\alpha \in P$ sending $m \cdot e_\alpha$ to
$m \cdot e_{g \cdot \alpha}$ if $g \cdot \alpha \in P$ and $-m \cdot e_{\nu(g \cdot \alpha)}$
otherwise. -/
noncomputable def signedRootSingleHom (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) (g : Γ) (α : pos) : M →+ (pos →₀ M) := by
  classical
  exact if h : g • α.1 ∈ pos then singleAddHom ⟨g • α.1, h⟩
    else -(singleAddHom (M := M) ⟨neg (g • α.1), (hpos _).mpr h⟩)

/-- Signed permutation endomorphism on $P \to_0 M$ induced by $g \in \Gamma$ via
`Finsupp.liftAddHom`. -/
noncomputable def signedRootEnd (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) (g : Γ) : (pos →₀ M) →+ (pos →₀ M) :=
  liftAddHom (signedRootSingleHom neg pos hpos g)

theorem signedRootEnd_def (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) (g : Γ) :
    signedRootEnd (M := M) neg pos hpos g = liftAddHom (signedRootSingleHom neg pos hpos g) := rfl

theorem signedRootEnd_single_pos (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) (g : Γ) (α : pos) (m : M) (h : g • α.1 ∈ pos) :
    signedRootEnd neg pos hpos g (single α m) = single ⟨g • α.1, h⟩ m := by
  classical simp [signedRootEnd, signedRootSingleHom, h]

theorem signedRootEnd_single_neg (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) (g : Γ) (α : pos) (m : M) (h : g • α.1 ∉ pos) :
    signedRootEnd neg pos hpos g (single α m) = -single ⟨neg (g • α.1), (hpos _).mpr h⟩ m := by
  classical simp [signedRootEnd, signedRootSingleHom, h]

/-- The identity $1 \in \Gamma$ acts trivially via `Finsupp.signedRootEnd`. -/
@[simp]
theorem signedRootEnd_one (neg : Δ → Δ) (pos : Set Δ) (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) :
    signedRootEnd (M := M) neg pos hpos (1 : Γ) = AddMonoidHom.id (pos →₀ M) := by
  apply addHom_ext; intro α m
  rw [signedRootEnd_single_pos neg pos hpos 1 α m (by simp [α.2]), AddMonoidHom.id_apply]
  congr 1; ext; simp

/-- When $\nu$ is an involution commuting with the $\Gamma$-action, `Finsupp.signedRootEnd`
respects multiplication in $\Gamma$. -/
theorem signedRootEnd_mul (neg : Δ → Δ) (pos : Set Δ) (hneg : Function.Involutive neg)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α)) (g₁ g₂ : Γ) :
    signedRootEnd (M := M) neg pos hpos (g₁ * g₂) =
      (signedRootEnd (M := M) neg pos hpos g₁).comp (signedRootEnd (M := M) neg pos hpos g₂) := by
  apply addHom_ext; intro α m; rw [AddMonoidHom.comp_apply]
  by_cases h₂ : g₂ • α.1 ∈ pos
  · rw [signedRootEnd_single_pos neg pos hpos g₂ α m h₂]
    by_cases h₁ : g₁ • (g₂ • α.1) ∈ pos
    · rw [signedRootEnd_single_pos neg pos hpos g₁ ⟨g₂ • α.1, h₂⟩ m h₁,
        signedRootEnd_single_pos neg pos hpos (g₁ * g₂) α m (by rwa [mul_smul])]
      congr 1; ext; simp [mul_smul]
    · rw [signedRootEnd_single_neg neg pos hpos g₁ ⟨g₂ • α.1, h₂⟩ m h₁,
        signedRootEnd_single_neg neg pos hpos (g₁ * g₂) α m (by rwa [mul_smul])]
      congr 2; ext; simp [mul_smul]
  · rw [signedRootEnd_single_neg neg pos hpos g₂ α m h₂, map_neg]
    by_cases h₁ : g₁ • neg (g₂ • α.1) ∈ pos
    · rw [signedRootEnd_single_pos neg pos hpos g₁ ⟨neg (g₂ • α.1), (hpos _).mpr h₂⟩ m h₁,
        signedRootEnd_single_neg neg pos hpos (g₁ * g₂) α m
          (by rw [mul_smul, ← hpos]; rwa [← hsmul])]
      congr 2; ext; simp [mul_smul, hsmul]
    · have h₁₂ : (g₁ * g₂) • α.1 ∈ pos := by
        rw [mul_smul]; by_contra hnot; exact h₁ (by rw [hsmul]; exact (hpos _).mpr hnot)
      rw [signedRootEnd_single_neg neg pos hpos g₁ ⟨neg (g₂ • α.1), (hpos _).mpr h₂⟩ m h₁,
        neg_neg, signedRootEnd_single_pos neg pos hpos (g₁ * g₂) α m h₁₂]
      congr 1; ext; simp [mul_smul, hsmul, hneg _]

/-- Bundled homomorphism action $\Gamma \to^* \mathrm{End}(P \to_0 M)$ of the signed root-basis
action. -/
noncomputable def signedRootHom (neg : Δ → Δ) (pos : Set Δ) (hneg : Function.Involutive neg)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α)) : Γ →* AddMonoid.End (pos →₀ M) where
  toFun := signedRootEnd neg pos hpos
  map_one' := signedRootEnd_one neg pos hpos
  map_mul' := signedRootEnd_mul neg pos hneg hpos hsmul

@[simp, grind =]
theorem signedRootHom_apply (neg : Δ → Δ) (pos : Set Δ) (hneg : Function.Involutive neg)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α)) (g : Γ) (f : pos →₀ M) :
    signedRootHom (M := M) neg pos hneg hpos hsmul g f = signedRootEnd neg pos hpos g f := rfl

/-- Scalar multiplication on $P \to_0 M$ induced by the signed root-basis action (not a global
instance to avoid diamonds with coefficient actions). -/
@[instance_reducible]
noncomputable def signedRootSMul (neg : Δ → Δ) (pos : Set Δ)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos) : SMul Γ (pos →₀ M) where
  smul g f := signedRootEnd neg pos hpos g f

/-- Genuine `DistribMulAction` of $\Gamma$ on $P \to_0 M$ extending the signed generator rule
(not a global instance to avoid diamonds with coefficient actions). -/
@[instance_reducible]
noncomputable def signedRootDistribMulAction (neg : Δ → Δ) (pos : Set Δ)
    (hneg : Function.Involutive neg) (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α)) : DistribMulAction Γ (pos →₀ M) where
  smul := (signedRootSMul (M := M) neg pos hpos).smul
  one_smul f := show signedRootEnd neg pos hpos (1 : Γ) f = f by simp
  mul_smul g₁ g₂ f := show signedRootEnd neg pos hpos (g₁ * g₂) f =
    signedRootEnd neg pos hpos g₁ (signedRootEnd neg pos hpos g₂ f) by
    rw [signedRootEnd_mul neg pos hneg hpos hsmul g₁ g₂, AddMonoidHom.comp_apply]
  smul_zero g := show signedRootEnd neg pos hpos g 0 = 0 from map_zero _
  smul_add g f₁ f₂ := show signedRootEnd neg pos hpos g (f₁ + f₂) =
    signedRootEnd neg pos hpos g f₁ + signedRootEnd neg pos hpos g f₂ from map_add _ f₁ f₂

/-- Multiplicative `MulDistribMulAction` of $\Gamma$ on $\mathrm{Multiplicative}(P \to_0 M)$
induced by `Finsupp.signedRootDistribMulAction`. -/
@[instance_reducible]
noncomputable def signedRootMulDistribMulAction (neg : Δ → Δ) (pos : Set Δ)
    (hneg : Function.Involutive neg) (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α)) :
    MulDistribMulAction Γ (Multiplicative (pos →₀ M)) where
  smul g x := Multiplicative.ofAdd (signedRootEnd neg pos hpos g x.toAdd)
  one_smul x := show Multiplicative.ofAdd (signedRootEnd neg pos hpos (1 : Γ) x.toAdd) = x by simp
  mul_smul g₁ g₂ x := show Multiplicative.ofAdd (signedRootEnd neg pos hpos (g₁ * g₂) x.toAdd) =
    Multiplicative.ofAdd (signedRootEnd neg pos hpos g₁ (signedRootEnd neg pos hpos g₂ x.toAdd)) by
    rw [signedRootEnd_mul neg pos hneg hpos hsmul g₁ g₂, AddMonoidHom.comp_apply]
  smul_one g := show Multiplicative.ofAdd (signedRootEnd neg pos hpos g 0) = 1 by simp
  smul_mul g x y := show Multiplicative.ofAdd (signedRootEnd neg pos hpos g (x.toAdd + y.toAdd)) =
    Multiplicative.ofAdd (signedRootEnd neg pos hpos g x.toAdd) *
      Multiplicative.ofAdd (signedRootEnd neg pos hpos g y.toAdd) by rw [map_add, ofAdd_add]

end MonoidAction

section GroupActionEval
variable [Group Γ] [MulAction Γ Δ] [AddCommGroup M]

/-- Coordinate formula for `Finsupp.signedRootEnd` at $\beta \in P$ when
$g^{-1} \cdot \beta \in P$. -/
theorem signedRootEnd_apply_pos (neg : Δ → Δ) (pos : Set Δ)
    (hneg : Function.Involutive neg) (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α))
    (g : Γ) (f : pos →₀ M) (β : pos) (h : g⁻¹ • β.1 ∈ pos) :
    signedRootEnd neg pos hpos g f β = f ⟨g⁻¹ • β.1, h⟩ := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add α m u _ _ ih =>
    simp only [map_add, coe_add, Pi.add_apply, ih]; congr 1
    by_cases hα : g • α.1 ∈ pos
    · rw [signedRootEnd_single_pos neg pos hpos g α m hα]
      have hiff : (⟨g • α.1, hα⟩ : pos) = β ↔ α = ⟨g⁻¹ • β.1, h⟩ := by
        simp [Subtype.ext_iff, eq_inv_smul_iff]
      simp [single_apply, hiff]
    · rw [signedRootEnd_single_neg neg pos hpos g α m hα]
      have hne1 : (⟨neg (g • α.1), (hpos _).mpr hα⟩ : pos) ≠ β := by
        intro heq'
        have h2 : g • α.1 = neg β.1 := by rw [← congrArg Subtype.val heq', hneg]
        have h3 : α.1 = neg (g⁻¹ • β.1) := by rw [← inv_smul_smul g α.1, h2, hsmul]
        exact ((hpos _).not.mpr (not_not.mpr h)) (h3 ▸ α.2)
      have hne2 : α ≠ ⟨g⁻¹ • β.1, h⟩ := fun heq' ↦
        hα ((by rw [congrArg Subtype.val heq', smul_inv_smul] : g • α.1 = β.1) ▸ β.2)
      simp [hne1, hne2]

/-- Coordinate formula for `Finsupp.signedRootEnd` at $\beta \in P$ when
$g^{-1} \cdot \beta \notin P$. -/
theorem signedRootEnd_apply_neg (neg : Δ → Δ) (pos : Set Δ)
    (hneg : Function.Involutive neg) (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α))
    (g : Γ) (f : pos →₀ M) (β : pos) (h : g⁻¹ • β.1 ∉ pos) :
    signedRootEnd neg pos hpos g f β = -f ⟨neg (g⁻¹ • β.1), (hpos _).mpr h⟩ := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add α m u _ _ ih =>
    simp only [map_add, coe_add, Pi.add_apply, ih, neg_add]; congr 1
    by_cases hα : g • α.1 ∈ pos
    · rw [signedRootEnd_single_pos neg pos hpos g α m hα]
      have hne1 : (⟨g • α.1, hα⟩ : pos) ≠ β := fun heq' ↦
        h ((by rw [← congrArg Subtype.val heq', inv_smul_smul] : g⁻¹ • β.1 = α.1) ▸ α.2)
      have hne2 : α ≠ ⟨neg (g⁻¹ • β.1), (hpos _).mpr h⟩ := by
        intro heq'
        have h1 : g • α.1 = neg β.1 := by rw [congrArg Subtype.val heq', hsmul, smul_inv_smul]
        exact ((hpos _).not.mpr (not_not.mpr β.2)) (h1 ▸ hα)
      simp [hne1, hne2]
    · rw [signedRootEnd_single_neg neg pos hpos g α m hα]
      have hiff : (⟨neg (g • α.1), (hpos _).mpr hα⟩ : pos) = β ↔
          α = ⟨neg (g⁻¹ • β.1), (hpos _).mpr h⟩ := by
        simp only [Subtype.ext_iff]
        refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, hsmul, smul_inv_smul, hneg]⟩
        have h2 : g • α.1 = neg β.1 := by rw [← h1, hneg]
        rw [← inv_smul_smul g α.1, h2, hsmul]
      simp only [coe_neg, Pi.neg_apply, single_apply, hiff]

end GroupActionEval

section EquivarianceCriterion

variable {Δ Γ G M : Type*}

/-- Assemble a finitely supported family $\Phi : \Delta \to (G \to^+ M)$ on $P$ into
$G \to^+ (P \to_0 M)$ sending $x \mapsto \sum_{\alpha \in P} \Phi_\alpha(x) e_\alpha$. -/
noncomputable def signedRootEval (pos : Set Δ) [AddZeroClass G] [AddCommMonoid M]
    (Φ : Δ → G →+ M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 0}.Finite) : G →+ (pos →₀ M) where
  toFun x := by
    classical
    exact Finsupp.onFinset (hfin x).toFinset (fun α ↦ Φ α.1 x)
      (fun α hα ↦ (hfin x).mem_toFinset.mpr hα)
  map_zero' := by ext α; simp
  map_add' x y := by ext α; simp

@[simp, grind =]
theorem signedRootEval_apply (pos : Set Δ) [AddZeroClass G] [AddCommMonoid M]
    (Φ : Δ → G →+ M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 0}.Finite) (x : G) (α : pos) :
    signedRootEval pos Φ hfin x α = Φ α.1 x := rfl

/-- **Equivariance criterion** (additive): a finitely supported, anti-conjugate, covariant family
$\Phi : \Delta \to (G \to^+ M)$ induces a $\Gamma$-equivariant map
`Finsupp.signedRootEval`. -/
theorem signedRootEval_smul (neg : Δ → Δ) (pos : Set Δ) [Group Γ] [MulAction Γ Δ]
    [AddCommMonoid G] [DistribMulAction Γ G] [AddCommGroup M] (hneg : Function.Involutive neg)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α))
    (Φ : Δ → G →+ M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 0}.Finite)
    (hanti : ∀ (α : Δ) (x : G), Φ (neg α) x = -Φ α x)
    (hcov : ∀ (g : Γ) (α : Δ) (x : G), Φ α (g • x) = Φ (g⁻¹ • α) x) (g : Γ) (x : G) :
    signedRootEval pos Φ hfin (g • x) =
      signedRootEnd neg pos hpos g (signedRootEval pos Φ hfin x) := by
  ext β; rw [signedRootEval_apply, hcov g β.1 x]
  by_cases h : g⁻¹ • β.1 ∈ pos
  · rw [signedRootEnd_apply_pos neg pos hneg hpos hsmul g _ β h, signedRootEval_apply]
  · rw [signedRootEnd_apply_neg neg pos hneg hpos hsmul g _ β h, signedRootEval_apply,
      hanti (g⁻¹ • β.1) x, neg_neg]

/-- Assemble a finitely supported family
$\Phi : \Delta \to (G \to^* \mathrm{Multiplicative}(M))$ on $P$ into
$G \to^* \mathrm{Multiplicative}(P \to_0 M)$. -/
noncomputable def signedRootEvalMul (pos : Set Δ) [Monoid G] [AddCommMonoid M]
    (Φ : Δ → G →* Multiplicative M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 1}.Finite) :
    G →* Multiplicative (pos →₀ M) :=
  AddMonoidHom.toMultiplicativeRight
    (signedRootEval pos (fun α ↦ (Φ α).toAdditiveLeft) (fun x ↦ hfin (Additive.toMul x)))

@[simp, grind =]
theorem signedRootEvalMul_apply (pos : Set Δ) [Monoid G] [AddCommMonoid M]
    (Φ : Δ → G →* Multiplicative M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 1}.Finite)
    (x : G) (α : pos) : (signedRootEvalMul pos Φ hfin x).toAdd α = (Φ α.1 x).toAdd := rfl

/-- **Equivariance criterion** (multiplicative): a finitely supported, anti-conjugate, covariant
family $\Phi : \Delta \to (G \to^* \mathrm{Multiplicative}(M))$ induces a $\Gamma$-equivariant
map `Finsupp.signedRootEvalMul`. -/
theorem signedRootEvalMul_smul (neg : Δ → Δ) (pos : Set Δ) [Group Γ] [MulAction Γ Δ]
    [Monoid G] [MulDistribMulAction Γ G] [AddCommGroup M] (hneg : Function.Involutive neg)
    (hpos : ∀ α : Δ, neg α ∈ pos ↔ α ∉ pos)
    (hsmul : ∀ (g : Γ) (α : Δ), g • neg α = neg (g • α))
    (Φ : Δ → G →* Multiplicative M) (hfin : ∀ x : G, {α : pos | Φ α.1 x ≠ 1}.Finite)
    (hanti : ∀ (α : Δ) (x : G), Φ (neg α) x = (Φ α x)⁻¹)
    (hcov : ∀ (g : Γ) (α : Δ) (x : G), Φ α (g • x) = Φ (g⁻¹ • α) x) (g : Γ) (x : G) :
    signedRootEvalMul pos Φ hfin (g • x) = Multiplicative.ofAdd
      (signedRootEnd neg pos hpos g (signedRootEvalMul pos Φ hfin x).toAdd) := by
  apply Multiplicative.toAdd.injective; ext β
  simp only [toAdd_ofAdd, signedRootEvalMul_apply, hcov g β.1 x]
  by_cases h : g⁻¹ • β.1 ∈ pos
  · rw [signedRootEnd_apply_pos neg pos hneg hpos hsmul g _ β h, signedRootEvalMul_apply]
  · rw [signedRootEnd_apply_neg neg pos hneg hpos hsmul g _ β h, signedRootEvalMul_apply,
      show (Φ (neg (g⁻¹ • β.1)) x).toAdd = -(Φ (g⁻¹ • β.1) x).toAdd by rw [hanti, toAdd_inv],
      neg_neg]

end EquivarianceCriterion
end SignedRootAction
end Finsupp

section Witnesses

namespace AddMonoidHom

/-- Concrete `[Nontrivial]` witness for `AddMonoidHom.prodKerEquivOfDualFamilyNat`: the first
projection $(\mathbb{N} \to_0 \mathbb{Z}) \times \mathbb{Z} \to^+ (\mathbb{N} \to_0 \mathbb{Z})$
admits a dual family and splits $\mathbb{N} \to_0 \mathbb{Z}$ as a direct summand. -/
theorem exists_prodKerEquivOfDualFamilyNat_nontrivial :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G) (φ : G →+ (ℕ →₀ ℤ))
      (_ : Function.Surjective φ) (h : ℕ → G), (∀ j, φ (h j) = Finsupp.single j 1) ∧
        Nonempty (G ≃+ (ℕ →₀ ℤ) × φ.ker) := by
  let φ : (ℕ →₀ ℤ) × ℤ →+ (ℕ →₀ ℤ) := AddMonoidHom.fst (ℕ →₀ ℤ) ℤ
  let h : ℕ → (ℕ →₀ ℤ) × ℤ := fun j ↦ (Finsupp.single j 1, 0)
  have hdual : ∀ j, φ (h j) = Finsupp.single j 1 := fun _ ↦ rfl
  exact ⟨(ℕ →₀ ℤ) × ℤ, inferInstance, inferInstance, φ,
    surjective_of_dualFamily φ h hdual, h, hdual, ⟨prodKerEquivOfDualFamilyNat φ h hdual⟩⟩

/-- Negative sharpness witness: `Int.castAddHom (ZMod 2) : ℤ →+ ZMod 2` does not split. -/
theorem not_exists_section_intCast_zmod_two :
    Function.Surjective (Int.castAddHom (ZMod 2)) ∧
      ¬ ∃ s : ZMod 2 →+ ℤ, (Int.castAddHom (ZMod 2)).comp s = AddMonoidHom.id (ZMod 2) := by
  refine ⟨ZMod.intCast_surjective, ?_⟩
  rintro ⟨s, hs⟩
  have h2 : (2 : ℕ) • s 1 = 0 := by
    rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 from by decide, map_zero]
  have hs1 : s 1 = 0 := (mul_eq_zero.mp (by rwa [nsmul_eq_mul] at h2)).resolve_left (by decide)
  have h1 := DFunLike.congr_fun hs 1
  simp only [comp_apply, id_apply, hs1, map_zero] at h1
  exact zero_ne_one h1

end AddMonoidHom

namespace MonoidHom

/-- Multiplicative negative sharpness witness:
$\mathrm{Multiplicative}(\mathbb{Z}) \to^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ does
not split. -/
theorem not_exists_section_intCast_zmod_two :
    Function.Surjective (Int.castAddHom (ZMod 2)).toMultiplicative ∧
      ¬ ∃ s : Multiplicative (ZMod 2) →* Multiplicative ℤ,
        (Int.castAddHom (ZMod 2)).toMultiplicative.comp s =
          MonoidHom.id (Multiplicative (ZMod 2)) := by
  refine ⟨ZMod.intCast_surjective, ?_⟩
  rintro ⟨s, hs⟩
  apply AddMonoidHom.not_exists_section_intCast_zmod_two.2
  exact ⟨AddMonoidHom.toMultiplicative.symm s,
    by ext x; exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hs (Multiplicative.ofAdd x))⟩

end MonoidHom

namespace Finsupp

private def zUnitsBoolSMul (u : ℤˣ) (b : Bool) : Bool := if u = 1 then b else !b

private theorem zUnitsBoolSMul_one (b : Bool) : zUnitsBoolSMul 1 b = b := by simp [zUnitsBoolSMul]

private theorem zUnitsBoolSMul_mul (u₁ u₂ : ℤˣ) (b : Bool) :
    zUnitsBoolSMul (u₁ * u₂) b = zUnitsBoolSMul u₁ (zUnitsBoolSMul u₂ b) := by
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₂ with rfl | rfl <;> cases b <;> decide

private theorem zUnitsBoolSMul_not (u : ℤˣ) (b : Bool) :
    zUnitsBoolSMul u (!b) = !(zUnitsBoolSMul u b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> cases b <;> decide

@[instance_reducible]
private def instMulActionZUnitsBool : MulAction ℤˣ Bool where
  smul := zUnitsBoolSMul; one_smul := zUnitsBoolSMul_one; mul_smul := zUnitsBoolSMul_mul

@[instance_reducible]
private def instDistribMulActionZUnitsInt : DistribMulAction ℤˣ ℤ where
  smul u x := (u : ℤ) * x; one_smul _ := one_mul _
  mul_smul u₁ u₂ x := show ((u₁ * u₂ : ℤˣ) : ℤ) * x = (u₁ : ℤ) * ((u₂ : ℤ) * x) by
    rw [Units.val_mul, mul_assoc]
  smul_zero _ := mul_zero _; smul_add _ _ _ := mul_add _ _ _

@[instance_reducible]
private def instTrivialDistribMulActionZUnitsInt : DistribMulAction ℤˣ ℤ where
  smul _ x := x; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := rfl; smul_add _ _ _ := rfl

private theorem zUnits_nontrivial : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩

private def witnessPos : Set Bool := {true}

private theorem witnessPos_iff (b : Bool) : (!b) ∈ witnessPos ↔ b ∉ witnessPos := by
  cases b <;> simp [witnessPos]

private def witnessPhi : Bool → ℤ →+ ℤ :=
  fun b ↦ if b then AddMonoidHom.id ℤ else -AddMonoidHom.id ℤ

private theorem witnessPhi_fin (x : ℤ) : {α : witnessPos | witnessPhi α.1 x ≠ 0}.Finite :=
  Set.toFinite _

/-- Concrete `[Nontrivial]` witness for `Finsupp.signedRootDistribMulAction` and
`Finsupp.signedRootEval_smul`. -/
theorem exists_signedRootEval_equivariant_nontrivial :
    ∃ (Δ : Type) (neg : Δ → Δ) (pos : Set Δ) (_ : Function.Involutive neg)
      (_ : ∀ α, neg α ∈ pos ↔ α ∉ pos)
      (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (_ : MulAction Γ Δ)
      (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G) (_ : DistribMulAction Γ G)
      (Φ : Δ → G →+ ℤ) (hfin : ∀ x, {α : pos | Φ α.1 x ≠ 0}.Finite),
      (∀ (g : Γ) (x : G), signedRootEval pos Φ hfin (g • x) =
        signedRootEnd neg pos (by assumption) g (signedRootEval pos Φ hfin x)) ∧
      ∃ g : Γ, ∃ x : G, signedRootEval pos Φ hfin (g • x) ≠ signedRootEval pos Φ hfin x := by
  have hanti : ∀ (b : Bool) (x : ℤ), witnessPhi (!b) x = -witnessPhi b x := fun b x ↦ by
    cases b <;> simp [witnessPhi]
  have hcov : ∀ (u : ℤˣ) (b : Bool) (x : ℤ),
      witnessPhi b (instDistribMulActionZUnitsInt.smul u x) =
        witnessPhi (instMulActionZUnitsBool.smul u⁻¹ b) x := by
    intro u b x; change witnessPhi b ((u : ℤ) * x) = witnessPhi (zUnitsBoolSMul u⁻¹ b) x
    have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> cases b <;>
      simp [witnessPhi, zUnitsBoolSMul, hinv]
  refine ⟨Bool, Bool.not, witnessPos, Bool.involutive_not, witnessPos_iff, ℤˣ, inferInstance,
    zUnits_nontrivial, instMulActionZUnitsBool, ℤ, inferInstance, inferInstance,
    instDistribMulActionZUnitsInt, witnessPhi, witnessPhi_fin,
    @signedRootEval_smul Bool ℤˣ ℤ ℤ Bool.not witnessPos _ instMulActionZUnitsBool _
      instDistribMulActionZUnitsInt _ Bool.involutive_not witnessPos_iff zUnitsBoolSMul_not
      witnessPhi witnessPhi_fin hanti hcov,
    -1, 1, ?_⟩
  intro heq; have hval := congrArg (fun f ↦ f ⟨true, rfl⟩) heq
  simp only [signedRootEval_apply, witnessPhi, ↓reduceIte, AddMonoidHom.id_apply] at hval
  change ((-1 : ℤˣ) : ℤ) * 1 = 1 at hval
  simp only [Units.val_neg, Units.val_one, mul_one] at hval; omega

/-- Sharpness witness: dropping covariance breaks equivariance of `Finsupp.signedRootEval`. -/
theorem exists_signedRootEval_not_equivariant_of_not_covariant :
    ∃ (Δ : Type) (neg : Δ → Δ) (pos : Set Δ) (_ : Function.Involutive neg)
      (hpos : ∀ α, neg α ∈ pos ↔ α ∉ pos)
      (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (_ : MulAction Γ Δ)
      (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G) (_ : DistribMulAction Γ G)
      (Φ : Δ → G →+ ℤ) (hfin : ∀ x, {α : pos | Φ α.1 x ≠ 0}.Finite)
      (g : Γ) (x : G),
      signedRootEval pos Φ hfin (g • x) ≠
        signedRootEnd neg pos hpos g (signedRootEval pos Φ hfin x) := by
  refine ⟨Bool, Bool.not, witnessPos, Bool.involutive_not, witnessPos_iff, ℤˣ, inferInstance,
    zUnits_nontrivial, instMulActionZUnitsBool, ℤ, inferInstance, inferInstance,
    instTrivialDistribMulActionZUnitsInt, witnessPhi, witnessPhi_fin, -1, 1, ?_⟩
  intro heq; have hval := congrArg (fun f ↦ f ⟨true, rfl⟩) heq
  have hneg : zUnitsBoolSMul (-1 : ℤˣ)⁻¹ true ∉ witnessPos := by
    simp [witnessPos, zUnitsBoolSMul]
  rw [signedRootEval_apply,
    @signedRootEnd_apply_neg Bool ℤˣ ℤ _ instMulActionZUnitsBool _ Bool.not witnessPos
      Bool.involutive_not witnessPos_iff zUnitsBoolSMul_not (-1) _ ⟨true, rfl⟩ hneg,
    signedRootEval_apply] at hval
  change (1 : ℤ) = -(if zUnitsBoolSMul (-1 : ℤˣ) true = false then (1 : ℤ) else -1) at hval
  simp [zUnitsBoolSMul] at hval

end Finsupp
end Witnesses
end
