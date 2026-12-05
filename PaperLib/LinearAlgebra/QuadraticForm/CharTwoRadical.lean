module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Polar vs Quadratic Radicals, Totally Singular Semidirect Products, and Grove's Lift Theorem

In characteristic `2`, the polar bilinear form $B_Q(x, y) = Q(x + y) - Q(x) - Q(y)$ of a quadratic
form $Q \colon W \to K$ is alternating ($B_Q(x, x) = 2 Q(x) = 0$), so $\ker(B_Q)$ can strictly
contain $\mathrm{rad}(Q) = \{x \in \ker(B_Q) \mid Q(x) = 0\}$. Following Grove (*Classical Groups
and Geometric Algebra*, 2002) and Hoffmann–Laghribi (2004), we establish:

1. **Polar vs quadratic radicals and splittings**: additivity of $Q$ along $\ker(B_Q)$, equivalence
   of $\mathrm{rad}(Q) = \bot$ with anisotropy (and in characteristic `2` injectivity) of
   $Q|_{\ker(B_Q)}$, isometric splitting $(W_1, Q|_{W_1}) \perp (\ker(B_Q), Q|_{\ker(B_Q)}) \simeq
   (W, Q)$ with nondegenerate polar pairing on $W_1$, and $\mathrm{O}(Q)$-invariance of radicals.
2. **Orthogonal groups of totally singular spaces** ($B_Q = 0$): triviality of $\mathrm{O}(Q)$ in
   the anisotropic characteristic-`2` case, $\mathrm{O}(0) \simeq \mathrm{GL}_R(M)$ and
   $\mathrm{GL}_n(R)$, and $\mathrm{O}(Q) \simeq \mathrm{Hom}_R(W_{\mathrm{an}}, \mathrm{rad}(Q))
   \rtimes \mathrm{GL}_R(\mathrm{rad}(Q))$ with finite-basis matrix specializations.
3. **Grove's lift theorem for nondefective degenerate spaces** ($\mathrm{rad}(Q) = \bot$): in
   characteristic `2`, $\mathrm{O}(Q)$ fixes $\ker(B_Q)$ pointwise, embeds into
   $\mathrm{Sp}(W_1, B_{Q|_{W_1}})$ along any complement $W_1$, and $\tau \in \mathrm{Sp}(W_1)$
   lifts uniquely to $\mathrm{O}(Q)$ iff $\forall w \in W_1,\, Q(\tau(w)) + Q(w) \in Q(\ker(B_Q))$,
   verified on concrete $\mathbb{Z}/2\mathbb{Z}$ benchmarks.

## Main declarations

* Polar vs quadratic radical: `QuadraticForm.map_add_of_mem_ker_polarBilin`,
  `QuadraticForm.map_add_of_mem_ker_polarBilin_right`,
  `QuadraticForm.mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero`,
  `QuadraticForm.anisotropic_restrict_ker_polarBilin_iff_radical_eq_bot`,
  `QuadraticForm.injective_restrict_ker_polarBilin_iff_radical_eq_bot`,
  `QuadraticForm.ker_polarBilin_eq_top_of_polarBilin_eq_zero`,
  `QuadraticForm.mem_radical_iff_of_polarBilin_eq_zero`,
  `QuadraticForm.injective_of_polarBilin_eq_zero_of_anisotropic`,
  `QuadraticForm.anisotropic_restrict_of_polarBilin_eq_zero_of_isCompl`,
  `QuadraticForm.injective_restrict_of_polarBilin_eq_zero_of_isCompl`,
  `QuadraticForm.nondegenerate_polarBilin_restrict_of_isCompl_ker`,
  `QuadraticForm.isometryEquivProdKerPolarBilinOfIsCompl`,
  `QuadraticForm.exists_isCompl_ker_polarBilin_isometryEquiv`,
  `QuadraticForm.map_ker_polarBilin_of_mem_orthogonalGroup`,
  `QuadraticForm.map_radical_of_mem_orthogonalGroup`, `QuadraticForm.radicalAutHom`.
* Totally singular spaces: `QuadraticForm.eq_one_of_polarBilin_eq_zero_of_anisotropic`,
  `QuadraticForm.orthogonalGroup_eq_bot_of_polarBilin_eq_zero_of_anisotropic`,
  `QuadraticForm.subsingleton_orthogonalGroup_of_polarBilin_eq_zero_of_anisotropic`,
  `QuadraticForm.orthogonalGroup_zero`, `QuadraticForm.orthogonalGroupZeroMulEquiv`,
  `QuadraticForm.orthogonalGroupZeroMatrixMulEquiv`,
  `QuadraticForm.sub_mem_radical_of_polarBilin_eq_zero_of_isCompl`,
  `QuadraticForm.totallySingularShearMap`, `QuadraticForm.totallySingularSemidirectAction`,
  `QuadraticForm.totallySingularOrthogonalMulEquiv`,
  `QuadraticForm.totallySingularMatrixSemidirectAction`,
  `QuadraticForm.totallySingularOrthogonalMatrixMulEquiv`,
  `QuadraticForm.totallySingularOrthogonalFinMatrixMulEquiv`.
* Grove's theorem & `ZMod 2` benchmarks:
  `QuadraticForm.apply_eq_self_of_mem_ker_polarBilin_of_radical_eq_bot`,
  `QuadraticForm.groveSymplecticHom`, `QuadraticForm.groveRadicalMap`,
  `QuadraticForm.apply_coe_eq_groveSymplecticHom_add_groveRadicalMap`,
  `QuadraticForm.groveSymplecticHom_injective`, `QuadraticForm.groveAdmissibleSpSubgroup`,
  `QuadraticForm.existsUnique_orthogonalGroup_groveSymplecticHom_eq`,
  `QuadraticForm.range_groveSymplecticHom_eq_groveAdmissibleSpSubgroup`,
  `QuadraticForm.groveOrthogonalMulEquiv`, `QuadraticForm.groveOrthogonalFullSpMulEquiv`,
  `QuadraticForm.charTwoNondefectiveFormThree`,
  `QuadraticForm.finrank_ker_polarBilin_charTwoNondefectiveFormThree`,
  `QuadraticForm.radical_charTwoNondefectiveFormThree`, `QuadraticForm.charTwoSymplecticPlaneThree`,
  `QuadraticForm.isCompl_charTwoSymplecticPlaneThree`,
  `QuadraticForm.forall_existsUnique_groveSymplecticHom_charTwoNondefectiveFormThree`,
  `QuadraticForm.charTwoTotallySingularFormTwo`,
  `QuadraticForm.polarBilin_charTwoTotallySingularFormTwo`,
  `QuadraticForm.radical_charTwoTotallySingularFormTwo`,
  `QuadraticForm.finrank_radical_charTwoTotallySingularFormTwo`,
  `QuadraticForm.card_orthogonalGroup_charTwoTotallySingularFormTwo`,
  `QuadraticForm.ker_polarBilin_charTwoNondefectiveFormThree`,
  `QuadraticForm.groveSymplecticHom_mem_groveAdmissibleSpSubgroup`,
  `QuadraticForm.groveAdmissibleSpSubgroup_eq_top_of_surjective`,
  `QuadraticForm.apply_eq_totallySingularShearMap_add`.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

private lemma add_self_eq_zero_of_charTwo (S : Type*) [CommRing S] [CharP S 2]
    {N : Type*} [AddCommGroup N] [Module S N] (x : N) : x + x = 0 := by
  calc
    x + x = (1 : S) • x + (1 : S) • x := by simp
    _ = ((2 : ℕ) : S) • x := by rw [← add_smul]; norm_num
    _ = 0 := by rw [CharP.cast_eq_zero S 2, zero_smul]

/-! ### Part 1: Polar radical vs quadratic radical and complementary splittings -/

section PolarVsQuadraticRadical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Adding a vector in `Q.polarBilin.ker` on the left is additive for `Q`. -/
theorem map_add_of_mem_ker_polarBilin {Q : QuadraticForm R M} {x : M}
    (hx : x ∈ Q.polarBilin.ker) (y : M) : Q (x + y) = Q x + Q y := by
  have hxy : polar Q x y = 0 := by
    simpa only [polarBilin_apply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  rw [QuadraticMap.map_add Q x y, hxy, add_zero]

/-- Adding a vector in `Q.polarBilin.ker` on the right is additive for `Q`. -/
theorem map_add_of_mem_ker_polarBilin_right {Q : QuadraticForm R M} (x : M) {y : M}
    (hy : y ∈ Q.polarBilin.ker) : Q (x + y) = Q x + Q y := by
  rw [add_comm, map_add_of_mem_ker_polarBilin hy x, add_comm]

/-- A vector belongs to `Q.radical` iff it belongs to `Q.polarBilin.ker` and `Q x = 0`. -/
theorem mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero {Q : QuadraticForm R M} {x : M} :
    x ∈ Q.radical ↔ x ∈ Q.polarBilin.ker ∧ Q x = 0 := by
  rw [QuadraticMap.mem_radical_iff', LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun ⟨hx0, hadd⟩ ↦ ⟨fun y ↦ ?_, hx0⟩, fun ⟨hker, hx0⟩ ↦ ⟨hx0, fun y ↦ ?_⟩⟩
  · simp only [polarBilin_apply_apply, polar, hadd y, hx0, sub_zero, sub_self, LinearMap.zero_apply]
  · simpa only [polarBilin_apply_apply, polar, hx0, sub_zero, LinearMap.zero_apply,
      sub_eq_zero] using hker y

/-- The restriction of `Q` to `Q.polarBilin.ker` is anisotropic if and only if `Q.radical = ⊥`. -/
@[simp, grind =] theorem anisotropic_restrict_ker_polarBilin_iff_radical_eq_bot
    {Q : QuadraticForm R M} : (Q.restrict Q.polarBilin.ker).Anisotropic ↔ Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun han x hx ↦ ?_, fun hbot ⟨x, hx⟩ hQx ↦ Subtype.ext ?_⟩
  · obtain ⟨hker, hx0⟩ := mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero.mp hx
    exact congrArg Subtype.val (han ⟨x, hker⟩ hx0)
  · exact hbot x (mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero.mpr ⟨hx, hQx⟩)

/-- In characteristic `2`, `Q.restrict Q.polarBilin.ker` is injective iff `Q.radical = ⊥`. -/
theorem injective_restrict_ker_polarBilin_iff_radical_eq_bot [CharP R 2] {Q : QuadraticForm R M} :
    Function.Injective (Q.restrict Q.polarBilin.ker) ↔ Q.radical = ⊥ := by
  rw [← anisotropic_restrict_ker_polarBilin_iff_radical_eq_bot]
  refine ⟨fun hinj x hx ↦ hinj (hx.trans (map_zero _).symm), fun han x y hxy ↦ ?_⟩
  refine sub_eq_zero.mp (han (x - y) ?_)
  change Q ((x : M) - (y : M)) = 0
  rw [sub_eq_add_neg, map_add_of_mem_ker_polarBilin x.2, QuadraticMap.map_neg]
  change Q.restrict Q.polarBilin.ker x + Q.restrict Q.polarBilin.ker y = 0
  rw [hxy, add_self_eq_zero_of_charTwo R]

/-- For a totally singular form (`Q.polarBilin = 0`), the polar kernel is `⊤`. -/
theorem ker_polarBilin_eq_top_of_polarBilin_eq_zero {Q : QuadraticForm R M}
    (hQ : Q.polarBilin = 0) : Q.polarBilin.ker = ⊤ := by rw [hQ, LinearMap.ker_zero]

/-- For a totally singular form (`Q.polarBilin = 0`), `Q.radical` is the zero locus of `Q`. -/
theorem mem_radical_iff_of_polarBilin_eq_zero {Q : QuadraticForm R M} (hQ : Q.polarBilin = 0)
    {x : M} : x ∈ Q.radical ↔ Q x = 0 := by
  simp [mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero,
    ker_polarBilin_eq_top_of_polarBilin_eq_zero hQ]

/-- In characteristic `2`, an anisotropic totally singular quadratic form is injective. -/
theorem injective_of_polarBilin_eq_zero_of_anisotropic [CharP R 2] {Q : QuadraticForm R M}
    (hQ : Q.polarBilin = 0) (han : Q.Anisotropic) : Function.Injective Q := fun x y hxy ↦ by
  have hx : x ∈ Q.polarBilin.ker := by simp [hQ]
  refine sub_eq_zero.mp (han (x - y) ?_)
  rw [sub_eq_add_neg, map_add_of_mem_ker_polarBilin hx, QuadraticMap.map_neg, hxy,
    add_self_eq_zero_of_charTwo R]

/-- If `Q.polarBilin = 0` and `IsCompl Q.radical W_an`, then `Q.restrict W_an` is anisotropic. -/
theorem anisotropic_restrict_of_polarBilin_eq_zero_of_isCompl {Q : QuadraticForm R M}
    {W_an : Submodule R M} (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an) :
    (Q.restrict W_an).Anisotropic := fun u hu ↦ by
  have hmem : (u : M) ∈ Q.radical ⊓ W_an := ⟨(mem_radical_iff_of_polarBilin_eq_zero hQ).mpr hu, u.2⟩
  rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem

/-- In characteristic `2`, if `Q.polarBilin = 0` and `IsCompl Q.radical W_an`, then
`Q.restrict W_an` is injective. -/
theorem injective_restrict_of_polarBilin_eq_zero_of_isCompl [CharP R 2] {Q : QuadraticForm R M}
    {W_an : Submodule R M} (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an) :
    Function.Injective (Q.restrict W_an) :=
  injective_of_polarBilin_eq_zero_of_anisotropic
    (by rw [polarBilin_restrict, hQ]; exact LinearMap.ext₂ fun _ _ ↦ rfl)
    (anisotropic_restrict_of_polarBilin_eq_zero_of_isCompl hQ hC)

/-- For any complement `W₁` to `Q.polarBilin.ker`, `(Q.restrict W₁).polarBilin` is nondegenerate. -/
theorem nondegenerate_polarBilin_restrict_of_isCompl_ker {Q : QuadraticForm R M}
    {W₁ : Submodule R M} (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    LinearMap.BilinForm.Nondegenerate (Q.restrict W₁).polarBilin := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    ((Q.restrict W₁).isSymm_polarBilin).isRefl).mpr fun w hw ↦ ?_
  have hw_ker : (w : M) ∈ Q.polarBilin.ker := LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
    obtain ⟨w', hw', r, hr, rfl⟩ :=
      Submodule.mem_sup.mp (hW₁.sup_eq_top ▸ Submodule.mem_top (x := x))
    have hww' : Q.polarBilin (w : M) w' = 0 := by
      simpa only [polarBilin_restrict, LinearMap.domRestrict₁₂_apply] using hw ⟨w', hw'⟩
    have hwr : Q.polarBilin (w : M) r = 0 := by
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
      simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp hr) (w : M)
    simp only [map_add, hww', hwr, add_zero, LinearMap.zero_apply]
  have hmem : (w : M) ∈ W₁ ⊓ Q.polarBilin.ker := ⟨w.2, hw_ker⟩
  rw [hW₁.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem

/-- Given `hW₁ : IsCompl W₁ Q.polarBilin.ker`, `(M, Q)` splits isometrically as
`(W₁, Q.restrict W₁) ⊥ (Q.polarBilin.ker, Q.restrict Q.polarBilin.ker)`. -/
noncomputable def isometryEquivProdKerPolarBilinOfIsCompl (Q : QuadraticForm R M)
    {W₁ : Submodule R M} (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    ((Q.restrict W₁).prod (Q.restrict Q.polarBilin.ker)).IsometryEquiv Q where
  toLinearEquiv := W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁
  map_app' p := by
    change Q (W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁ p) = _
    rw [Submodule.coe_prodEquivOfIsCompl', QuadraticMap.prod_apply, QuadraticMap.restrict_apply,
      QuadraticMap.restrict_apply, map_add_of_mem_ker_polarBilin_right (p.1 : M) p.2.2]

/-- Underlying linear equivalence of `isometryEquivProdKerPolarBilinOfIsCompl`. -/
theorem isometryEquivProdKerPolarBilinOfIsCompl_def (Q : QuadraticForm R M)
    {W₁ : Submodule R M} (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    (isometryEquivProdKerPolarBilinOfIsCompl Q hW₁).toLinearEquiv =
      W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁ := by rfl

@[simp, grind =] theorem isometryEquivProdKerPolarBilinOfIsCompl_apply (Q : QuadraticForm R M)
    {W₁ : Submodule R M} (hW₁ : IsCompl W₁ Q.polarBilin.ker) (p : W₁ × Q.polarBilin.ker) :
    isometryEquivProdKerPolarBilinOfIsCompl Q hW₁ p = (p.1 : M) + (p.2 : M) :=
  Submodule.coe_prodEquivOfIsCompl' (p := W₁) (q := Q.polarBilin.ker) hW₁ p

@[simp, grind =] theorem isometryEquivProdKerPolarBilinOfIsCompl_symm_apply (Q : QuadraticForm R M)
    {W₁ : Submodule R M} (hW₁ : IsCompl W₁ Q.polarBilin.ker) (x : M) :
    (isometryEquivProdKerPolarBilinOfIsCompl Q hW₁).symm x =
      (W₁.projectionOnto Q.polarBilin.ker hW₁ x,
        Q.polarBilin.ker.projectionOnto W₁ hW₁.symm x) :=
  Submodule.prodEquivOfIsCompl_symm_apply hW₁ x

/-- Every orthogonal automorphism of `Q` stabilizes `Q.polarBilin.ker`. -/
theorem map_ker_polarBilin_of_mem_orthogonalGroup {Q : QuadraticForm R M} {f : M ≃ₗ[R] M}
    (hf : f ∈ orthogonalGroup Q) : Q.polarBilin.ker.map f.toLinearMap = Q.polarBilin.ker := by
  ext y; simp only [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.ext_iff,
    polarBilin_apply_apply, LinearMap.zero_apply]
  refine ⟨fun h z ↦ ?_, fun h x ↦ ?_⟩
  · rw [← f.apply_symm_apply y, ← f.apply_symm_apply z, polar_apply_of_mem_orthogonalGroup hf]
    exact h (f.symm z)
  · rw [← polar_apply_of_mem_orthogonalGroup hf (f.symm y) x, f.apply_symm_apply]; exact h (f x)

@[simp, grind =] theorem map_ker_polarBilin_orthogonalGroup {Q : QuadraticForm R M}
    (g : orthogonalGroup Q) :
    Q.polarBilin.ker.map (g : M ≃ₗ[R] M).toLinearMap = Q.polarBilin.ker :=
  map_ker_polarBilin_of_mem_orthogonalGroup g.2

/-- Every orthogonal automorphism of `Q` stabilizes `Q.radical`. -/
theorem map_radical_of_mem_orthogonalGroup {Q : QuadraticForm R M} {f : M ≃ₗ[R] M}
    (hf : f ∈ orthogonalGroup Q) : Q.radical.map f.toLinearMap = Q.radical := by
  have hrad := (orthogonalGroupEquivIsometryEquiv Q ⟨f, hf⟩).map_radical
  rwa [QuadraticMap.toLinearEquiv_orthogonalGroupEquivIsometryEquiv] at hrad

@[simp, grind =] theorem map_radical_orthogonalGroup {Q : QuadraticForm R M}
    (g : orthogonalGroup Q) : Q.radical.map (g : M ≃ₗ[R] M).toLinearMap = Q.radical :=
  map_radical_of_mem_orthogonalGroup g.2

/-- Restriction of orthogonal automorphisms of `Q` to linear automorphisms of `Q.radical`. -/
def radicalAutHom (Q : QuadraticForm R M) : orthogonalGroup Q →* (Q.radical ≃ₗ[R] Q.radical) where
  toFun g := (g : M ≃ₗ[R] M).ofSubmodules Q.radical Q.radical (map_radical_orthogonalGroup g)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Explicit formula for `radicalAutHom`. -/
theorem radicalAutHom_def (Q : QuadraticForm R M) (g : orthogonalGroup Q) :
    radicalAutHom Q g =
      (g : M ≃ₗ[R] M).ofSubmodules Q.radical Q.radical (map_radical_orthogonalGroup g) := by rfl

@[simp, grind =] theorem coe_radicalAutHom_apply (Q : QuadraticForm R M) (g : orthogonalGroup Q)
    (r : Q.radical) : ((radicalAutHom Q g) r : M) = (g : M ≃ₗ[R] M) r := by rfl

end PolarVsQuadraticRadical

section PolarSplittingField

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Over a field, every `(W, Q)` admits a complement `W₁` to `Q.polarBilin.ker` with nondegenerate
`(Q.restrict W₁).polarBilin` and isometric splitting `(W₁, Q|_{W₁}) ⊥ (ker B_Q, Q|_{ker B_Q})`. -/
theorem exists_isCompl_ker_polarBilin_isometryEquiv (Q : QuadraticForm K W) :
    ∃ W₁ : Submodule K W, IsCompl W₁ Q.polarBilin.ker ∧
      LinearMap.BilinForm.Nondegenerate (Q.restrict W₁).polarBilin ∧
      Nonempty (((Q.restrict W₁).prod (Q.restrict Q.polarBilin.ker)).IsometryEquiv Q) :=
  let ⟨W₁, hW₁⟩ := Q.polarBilin.ker.exists_isCompl
  ⟨W₁, hW₁.symm, nondegenerate_polarBilin_restrict_of_isCompl_ker hW₁.symm,
    ⟨isometryEquivProdKerPolarBilinOfIsCompl Q hW₁.symm⟩⟩

end PolarSplittingField

/-! ### Part 2: Orthogonal group of a totally singular space -/

section TotallySingularExtremal

variable {R M W : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]

private noncomputable def linearEquivMatrixGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) : (M ≃ₗ[R] M) ≃* Matrix.GeneralLinearGroup ι R where
  toFun e :=
    { val := LinearMap.toMatrix b b e.toLinearMap, inv := LinearMap.toMatrix b b e.symm.toLinearMap
      val_inv := by rw [← LinearMap.toMatrix_comp, e.comp_symm, LinearMap.toMatrix_id]
      inv_val := by rw [← LinearMap.toMatrix_comp, e.symm_comp, LinearMap.toMatrix_id] }
  invFun A := LinearEquiv.ofLinearMap (Matrix.toLin b b (A : Matrix ι ι R))
    (Matrix.toLin b b ((A⁻¹ : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R))
    (by rw [← Matrix.toLin_mul, Units.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Units.inv_mul, Matrix.toLin_one])
  left_inv e := by ext x; simp
  right_inv A := by ext i j; simp
  map_mul' e₁ e₂ := Units.ext (LinearMap.toMatrix_comp b b b e₁.toLinearMap e₂.toLinearMap)

/-- In characteristic `2`, every orthogonal automorphism of an anisotropic totally singular form
equals `1`. -/
theorem eq_one_of_polarBilin_eq_zero_of_anisotropic [CharP R 2] {Q : QuadraticForm R W}
    (hQ : Q.polarBilin = 0) (han : Q.Anisotropic) (g : orthogonalGroup Q) : g = 1 := by
  ext x
  exact injective_of_polarBilin_eq_zero_of_anisotropic hQ han (map_app_of_mem_orthogonalGroup g.2 x)

/-- In characteristic `2`, the orthogonal group of an anisotropic totally singular form is `⊥`. -/
theorem orthogonalGroup_eq_bot_of_polarBilin_eq_zero_of_anisotropic [CharP R 2]
    {Q : QuadraticForm R W} (hQ : Q.polarBilin = 0) (han : Q.Anisotropic) :
    orthogonalGroup Q = ⊥ :=
  eq_bot_iff.mpr fun f hf ↦ Subgroup.mem_bot.mpr <|
    congrArg Subtype.val (eq_one_of_polarBilin_eq_zero_of_anisotropic hQ han ⟨f, hf⟩)

/-- In characteristic `2`, `orthogonalGroup Q` is a subsingleton for anisotropic totally singular
`Q`. -/
theorem subsingleton_orthogonalGroup_of_polarBilin_eq_zero_of_anisotropic [CharP R 2]
    {Q : QuadraticForm R W} (hQ : Q.polarBilin = 0) (han : Q.Anisotropic) :
    Subsingleton (orthogonalGroup Q) :=
  ⟨fun g₁ g₂ ↦ (eq_one_of_polarBilin_eq_zero_of_anisotropic hQ han g₁).trans
    (eq_one_of_polarBilin_eq_zero_of_anisotropic hQ han g₂).symm⟩

/-- Every linear automorphism preserves the zero quadratic form. -/
@[simp, grind =] theorem orthogonalGroup_zero : orthogonalGroup (0 : QuadraticForm R M) = ⊤ := by
  ext; simp

/-- `orthogonalGroup (0 : QuadraticForm R M)` is canonically isomorphic to `M ≃ₗ[R] M`. -/
def orthogonalGroupZeroMulEquiv : orthogonalGroup (0 : QuadraticForm R M) ≃* (M ≃ₗ[R] M) where
  toFun g := (g : M ≃ₗ[R] M)
  invFun e := ⟨e, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying function of `orthogonalGroupZeroMulEquiv`. -/
theorem orthogonalGroupZeroMulEquiv_def :
    ⇑(orthogonalGroupZeroMulEquiv (R := R) (M := M)) = Subtype.val := by rfl

@[simp, grind =] theorem orthogonalGroupZeroMulEquiv_apply
    (g : orthogonalGroup (0 : QuadraticForm R M)) :
    orthogonalGroupZeroMulEquiv g = (g : M ≃ₗ[R] M) := by rfl

@[simp, grind =] theorem coe_orthogonalGroupZeroMulEquiv_symm_apply (e : M ≃ₗ[R] M) :
    (orthogonalGroupZeroMulEquiv.symm e : M ≃ₗ[R] M) = e := by rfl

/-- Given a finite basis `b : Module.Basis ι R M`, `orthogonalGroup (0 : QuadraticForm R M)` is
canonically isomorphic to `Matrix.GeneralLinearGroup ι R`. -/
noncomputable def orthogonalGroupZeroMatrixMulEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) :
    orthogonalGroup (0 : QuadraticForm R M) ≃* Matrix.GeneralLinearGroup ι R :=
  orthogonalGroupZeroMulEquiv.trans (linearEquivMatrixGL b)

/-- Explicit matrix formula for `orthogonalGroupZeroMatrixMulEquiv`. -/
theorem orthogonalGroupZeroMatrixMulEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (g : orthogonalGroup (0 : QuadraticForm R M)) :
    (orthogonalGroupZeroMatrixMulEquiv b g : Matrix ι ι R) =
      LinearMap.toMatrix b b (g : M ≃ₗ[R] M).toLinearMap := by rfl

@[simp, grind =] theorem coe_orthogonalGroupZeroMatrixMulEquiv_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R M) (g : orthogonalGroup (0 : QuadraticForm R M)) :
    (orthogonalGroupZeroMatrixMulEquiv b g : Matrix ι ι R) =
      LinearMap.toMatrix b b (g : M ≃ₗ[R] M).toLinearMap := by rfl

@[simp, grind =] theorem coe_orthogonalGroupZeroMatrixMulEquiv_symm_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R M) (A : Matrix.GeneralLinearGroup ι R) :
    (((orthogonalGroupZeroMatrixMulEquiv b).symm A : M ≃ₗ[R] M).toLinearMap) =
      Matrix.toLin b b (A : Matrix ι ι R) := by rfl

end TotallySingularExtremal

section MatrixSemidirectAction

/-- Left matrix-multiplication action of `Matrix.GeneralLinearGroup ι_d R` on
`Multiplicative (Matrix ι_d ι_an R)`. -/
def totallySingularMatrixSemidirectAction (ι_d ι_an R : Type*) [CommRing R]
    [Fintype ι_d] [DecidableEq ι_d] :
    Matrix.GeneralLinearGroup ι_d R →* MulAut (Multiplicative (Matrix ι_d ι_an R)) where
  toFun A := AddEquiv.toMultiplicative
    { toFun := fun M ↦ (A : Matrix ι_d ι_d R) * M
      invFun := fun M ↦ ((A⁻¹ : Matrix.GeneralLinearGroup ι_d R) : Matrix ι_d ι_d R) * M
      left_inv := fun M ↦ by simp [← Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [← Matrix.mul_assoc]
      map_add' := fun M₁ M₂ ↦ Matrix.mul_add (A : Matrix ι_d ι_d R) M₁ M₂ }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Matrix.mul_assoc]

/-- Explicit formula for `totallySingularMatrixSemidirectAction`. -/
theorem totallySingularMatrixSemidirectAction_def (ι_d ι_an R : Type*) [CommRing R]
    [Fintype ι_d] [DecidableEq ι_d] (A : Matrix.GeneralLinearGroup ι_d R) :
    ⇑(totallySingularMatrixSemidirectAction ι_d ι_an R A) =
      fun m ↦ Multiplicative.ofAdd ((A : Matrix ι_d ι_d R) * Multiplicative.toAdd m) := by rfl

@[simp, grind =] theorem totallySingularMatrixSemidirectAction_apply (ι_d ι_an R : Type*)
    [CommRing R] [Fintype ι_d] [DecidableEq ι_d] (A : Matrix.GeneralLinearGroup ι_d R)
    (M : Matrix ι_d ι_an R) :
    totallySingularMatrixSemidirectAction ι_d ι_an R A (Multiplicative.ofAdd M) =
      Multiplicative.ofAdd ((A : Matrix ι_d ι_d R) * M) := by rfl

end MatrixSemidirectAction

section TotallySingularSemidirect

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- Post-composition action of `Q.radical ≃ₗ[R] Q.radical` on
`Multiplicative (W_an →ₗ[R] Q.radical)`. -/
def totallySingularSemidirectAction (Q : QuadraticForm R W) (W_an : Submodule R W) :
    (Q.radical ≃ₗ[R] Q.radical) →* MulAut (Multiplicative (W_an →ₗ[R] Q.radical)) where
  toFun ψ := AddEquiv.toMultiplicative
    { toFun := fun M ↦ ψ.toLinearMap ∘ₗ M, invFun := fun M ↦ ψ.symm.toLinearMap ∘ₗ M
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Explicit action formula for `totallySingularSemidirectAction`. -/
theorem totallySingularSemidirectAction_def (Q : QuadraticForm R W) (W_an : Submodule R W)
    (ψ : Q.radical ≃ₗ[R] Q.radical) : ⇑(totallySingularSemidirectAction Q W_an ψ) =
      fun m ↦ Multiplicative.ofAdd (ψ.toLinearMap ∘ₗ Multiplicative.toAdd m) := by rfl

@[simp, grind =] theorem totallySingularSemidirectAction_apply (Q : QuadraticForm R W)
    (W_an : Submodule R W) (ψ : Q.radical ≃ₗ[R] Q.radical) (M : W_an →ₗ[R] Q.radical) :
    totallySingularSemidirectAction Q W_an ψ (Multiplicative.ofAdd M) =
      Multiplicative.ofAdd (ψ.toLinearMap ∘ₗ M) := by rfl

@[simp, grind =] theorem totallySingularSemidirectAction_symm_apply (Q : QuadraticForm R W)
    (W_an : Submodule R W) (ψ : Q.radical ≃ₗ[R] Q.radical) (M : W_an →ₗ[R] Q.radical) :
    (totallySingularSemidirectAction Q W_an ψ).symm (Multiplicative.ofAdd M) =
      Multiplicative.ofAdd (ψ.symm.toLinearMap ∘ₗ M) := by rfl

variable {Q : QuadraticForm R W} {W_an : Submodule R W}

/-- Radical-projection shear component `W_an →ₗ[R] Q.radical` of `g : orthogonalGroup Q`. -/
noncomputable def totallySingularShearMap (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) :
    W_an →ₗ[R] Q.radical :=
  Q.radical.projectionOnto W_an hC ∘ₗ (g : W ≃ₗ[R] W).toLinearMap ∘ₗ W_an.subtype

/-- Explicit definition of `totallySingularShearMap`. -/
theorem totallySingularShearMap_def (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) :
    totallySingularShearMap hC g =
      Q.radical.projectionOnto W_an hC ∘ₗ (g : W ≃ₗ[R] W).toLinearMap ∘ₗ W_an.subtype := by rfl

@[simp, grind =] theorem totallySingularShearMap_apply (hC : IsCompl Q.radical W_an)
    (g : orthogonalGroup Q) (u : W_an) :
    totallySingularShearMap hC g u = Q.radical.projectionOnto W_an hC ((g : W ≃ₗ[R] W) u) := by rfl

/-- In characteristic `2`, for `Q.polarBilin = 0` and `hC : IsCompl Q.radical W_an`, every
`g ∈ orthogonalGroup Q` satisfies `g u - u ∈ Q.radical` for all `u ∈ W_an`. -/
theorem sub_mem_radical_of_polarBilin_eq_zero_of_isCompl [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) (u : W_an) :
    (g : W ≃ₗ[R] W) u - (u : W) ∈ Q.radical := by
  set r : Q.radical := Q.radical.projectionOnto W_an hC ((g : W ≃ₗ[R] W) u)
  set u' : W_an := W_an.projectionOnto Q.radical hC.symm ((g : W ≃ₗ[R] W) u)
  have hdecomp : (r : W) + (u' : W) = (g : W ≃ₗ[R] W) u :=
    Submodule.projection_add_projection_eq_self hC ((g : W ≃ₗ[R] W) u)
  have hQu' : Q.restrict W_an u' = Q.restrict W_an u := by
    change Q (u' : W) = Q (u : W)
    rw [← (QuadraticMap.mem_radical_iff'.mp r.2).2 (u' : W), hdecomp,
      map_app_of_mem_orthogonalGroup g.2]
  rw [injective_restrict_of_polarBilin_eq_zero_of_isCompl hQ hC hQu'] at hdecomp
  rw [(eq_sub_iff_add_eq.mpr hdecomp).symm]; exact r.2

/-- In characteristic `2`, when `Q.polarBilin = 0` and `hC : IsCompl Q.radical W_an`, every
`g : orthogonalGroup Q` acts on `u : W_an` as `g u = totallySingularShearMap hC g u + u`. -/
theorem apply_eq_totallySingularShearMap_add [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) (u : W_an) :
    (g : W ≃ₗ[R] W) u = (totallySingularShearMap hC g u : W) + (u : W) := by
  have hmem := sub_mem_radical_of_polarBilin_eq_zero_of_isCompl hQ hC g u
  have hproj : Q.radical.projectionOnto W_an hC ((g : W ≃ₗ[R] W) u) =
      ⟨(g : W ≃ₗ[R] W) u - (u : W), hmem⟩ := by
    conv_lhs => rw [(sub_add_cancel ((g : W ≃ₗ[R] W) u) (u : W)).symm]
    rw [map_add, Submodule.projectionOnto_apply_of_mem_left hC hmem,
      Submodule.projectionOnto_apply_right hC u, add_zero]
  rw [totallySingularShearMap_apply, hproj]; exact (sub_add_cancel _ _).symm

private noncomputable def blockTriangularLinearEquiv (hC : IsCompl Q.radical W_an)
    (M : W_an →ₗ[R] Q.radical) (ψ : Q.radical ≃ₗ[R] Q.radical) : W ≃ₗ[R] W :=
  let E : (Q.radical × W_an) ≃ₗ[R] (Q.radical × W_an) :=
    { toFun := fun p ↦ (ψ p.1 + M p.2, p.2), invFun := fun p ↦ (ψ.symm (p.1 - M p.2), p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  (Q.radical.prodEquivOfIsCompl W_an hC).symm.trans (E.trans (Q.radical.prodEquivOfIsCompl W_an hC))

private noncomputable def blockTriangularOrthogonal (hC : IsCompl Q.radical W_an)
    (M : W_an →ₗ[R] Q.radical) (ψ : Q.radical ≃ₗ[R] Q.radical) : orthogonalGroup Q :=
  ⟨blockTriangularLinearEquiv hC M ψ, mem_orthogonalGroup_iff.mpr fun x ↦ by
    let e := Q.radical.prodEquivOfIsCompl W_an hC
    set p := e.symm x
    have hx : x = (p.1 : W) + (p.2 : W) := by
      simpa [e, p, Submodule.coe_prodEquivOfIsCompl'] using (e.apply_symm_apply x).symm
    change Q (e (ψ p.1 + M p.2, p.2)) = Q x
    rw [Submodule.coe_prodEquivOfIsCompl', (QuadraticMap.mem_radical_iff'.mp (ψ p.1 + M p.2).2).2,
      hx, (QuadraticMap.mem_radical_iff'.mp p.1.2).2]⟩

private lemma blockTriangularOrthogonal_apply_radical (hC : IsCompl Q.radical W_an)
    (M : W_an →ₗ[R] Q.radical) (ψ : Q.radical ≃ₗ[R] Q.radical) (r : Q.radical) :
    (blockTriangularOrthogonal hC M ψ : W ≃ₗ[R] W) r = (ψ r : W) := by
  change Q.radical.prodEquivOfIsCompl W_an hC
      (ψ ((Q.radical.prodEquivOfIsCompl W_an hC).symm r).1 +
        M ((Q.radical.prodEquivOfIsCompl W_an hC).symm r).2,
      ((Q.radical.prodEquivOfIsCompl W_an hC).symm r).2) = (ψ r : W)
  rw [Submodule.prodEquivOfIsCompl_symm_apply, Submodule.projectionOnto_apply_left hC r,
    Submodule.projectionOnto_apply_right hC.symm r]
  simp [Submodule.coe_prodEquivOfIsCompl']

private lemma blockTriangularOrthogonal_apply_compl (hC : IsCompl Q.radical W_an)
    (M : W_an →ₗ[R] Q.radical) (ψ : Q.radical ≃ₗ[R] Q.radical) (u : W_an) :
    (blockTriangularOrthogonal hC M ψ : W ≃ₗ[R] W) u = (M u : W) + (u : W) := by
  change Q.radical.prodEquivOfIsCompl W_an hC
      (ψ ((Q.radical.prodEquivOfIsCompl W_an hC).symm u).1 +
        M ((Q.radical.prodEquivOfIsCompl W_an hC).symm u).2,
      ((Q.radical.prodEquivOfIsCompl W_an hC).symm u).2) = (M u : W) + (u : W)
  rw [Submodule.prodEquivOfIsCompl_symm_apply, Submodule.projectionOnto_apply_right hC u,
    Submodule.projectionOnto_apply_left hC.symm u]
  simp [Submodule.coe_prodEquivOfIsCompl']

/-- **Semidirect product decomposition of `orthogonalGroup Q` for totally singular spaces.**
Over `R` of characteristic `2`, if `Q.polarBilin = 0` and `hC : IsCompl Q.radical W_an`, then
`orthogonalGroup Q ≃* Multiplicative (W_an →ₗ[R] Q.radical) ⋊[...] (Q.radical ≃ₗ[R] Q.radical)`. -/
noncomputable def totallySingularOrthogonalMulEquiv [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) : orthogonalGroup Q ≃*
      Multiplicative (W_an →ₗ[R] Q.radical) ⋊[totallySingularSemidirectAction Q W_an]
        (Q.radical ≃ₗ[R] Q.radical) where
  toFun g := ⟨Multiplicative.ofAdd (totallySingularShearMap hC g), radicalAutHom Q g⟩
  invFun s := blockTriangularOrthogonal hC (Multiplicative.toAdd s.left) s.right
  left_inv g := Subtype.ext <| LinearEquiv.ext fun x ↦ by
    obtain ⟨r, hr, u, hu, rfl⟩ :=
      Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, map_add, blockTriangularOrthogonal_apply_radical hC _ _ ⟨r, hr⟩,
      blockTriangularOrthogonal_apply_compl hC _ _ ⟨u, hu⟩, toAdd_ofAdd, coe_radicalAutHom_apply,
      ← apply_eq_totallySingularShearMap_add hQ hC g ⟨u, hu⟩]
  right_inv s := by
    ext : 1
    · apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]; ext u
      simp only [totallySingularShearMap_apply,
        blockTriangularOrthogonal_apply_compl hC (Multiplicative.toAdd s.left) s.right u,
        map_add, Submodule.projectionOnto_apply_left hC,
        Submodule.projectionOnto_apply_right hC u, add_zero]
    · ext r
      exact blockTriangularOrthogonal_apply_radical hC (Multiplicative.toAdd s.left) s.right r
  map_mul' g₁ g₂ := by
    ext : 1
    · simp only [SemidirectProduct.mul_left, totallySingularSemidirectAction_apply, ← ofAdd_add]
      congr 1; refine LinearMap.ext fun u ↦ Subtype.ext ?_
      have hrad_mem : (g₁ : W ≃ₗ[R] W) (totallySingularShearMap hC g₂ u) ∈ Q.radical :=
        (radicalAutHom Q g₁ (totallySingularShearMap hC g₂ u)).2
      calc
        (totallySingularShearMap hC (g₁ * g₂) u : W) =
            (Q.radical.projectionOnto W_an hC
              ((g₁ : W ≃ₗ[R] W) (totallySingularShearMap hC g₂ u) +
                ((totallySingularShearMap hC g₁ u : W) + (u : W))) : W) := by
          change (Q.radical.projectionOnto W_an hC ((g₁ : W ≃ₗ[R] W) ((g₂ : W ≃ₗ[R] W) u)) : W) = _
          rw [apply_eq_totallySingularShearMap_add hQ hC g₂ u, map_add,
            apply_eq_totallySingularShearMap_add hQ hC g₁ u]
        _ = (totallySingularShearMap hC g₁ u : W) +
              ((radicalAutHom Q g₁) (totallySingularShearMap hC g₂ u) : W) := by
          rw [map_add, map_add, Submodule.projectionOnto_apply_of_mem_left hC hrad_mem,
            Submodule.projectionOnto_apply_left hC, Submodule.projectionOnto_apply_right hC u,
            add_zero, Submodule.coe_add, add_comm]; rfl
    · exact map_mul (radicalAutHom Q) g₁ g₂

/-- Explicit components of `totallySingularOrthogonalMulEquiv`. -/
theorem totallySingularOrthogonalMulEquiv_def [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) :
    totallySingularOrthogonalMulEquiv hQ hC g =
      ⟨Multiplicative.ofAdd (totallySingularShearMap hC g), radicalAutHom Q g⟩ := by rfl

@[simp, grind =] theorem left_totallySingularOrthogonalMulEquiv [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) :
    (totallySingularOrthogonalMulEquiv hQ hC g).left =
      Multiplicative.ofAdd (totallySingularShearMap hC g) := by rfl

@[simp, grind =] theorem right_totallySingularOrthogonalMulEquiv [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) (g : orthogonalGroup Q) :
    (totallySingularOrthogonalMulEquiv hQ hC g).right = radicalAutHom Q g := by rfl

@[simp, grind =] theorem coe_totallySingularOrthogonalMulEquiv_symm_apply_radical [CharP R 2]
    (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an)
    (s : Multiplicative (W_an →ₗ[R] Q.radical) ⋊[totallySingularSemidirectAction Q W_an]
      (Q.radical ≃ₗ[R] Q.radical)) (r : Q.radical) :
    (((totallySingularOrthogonalMulEquiv hQ hC).symm s : W ≃ₗ[R] W) r : W) = (s.right r : W) :=
  blockTriangularOrthogonal_apply_radical hC (Multiplicative.toAdd s.left) s.right r

@[simp, grind =] theorem coe_totallySingularOrthogonalMulEquiv_symm_apply_compl [CharP R 2]
    (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an)
    (s : Multiplicative (W_an →ₗ[R] Q.radical) ⋊[totallySingularSemidirectAction Q W_an]
      (Q.radical ≃ₗ[R] Q.radical)) (u : W_an) :
    (((totallySingularOrthogonalMulEquiv hQ hC).symm s : W ≃ₗ[R] W) u : W) =
      (Multiplicative.toAdd s.left u : W) + (u : W) :=
  blockTriangularOrthogonal_apply_compl hC (Multiplicative.toAdd s.left) s.right u

/-- Finite-basis matrix specialization of `totallySingularOrthogonalMulEquiv`. -/
noncomputable def totallySingularOrthogonalMatrixMulEquiv [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) {ι_d ι_an : Type*} [Fintype ι_d] [DecidableEq ι_d]
    [Fintype ι_an] [DecidableEq ι_an] (b_rad : Module.Basis ι_d R Q.radical)
    (b_an : Module.Basis ι_an R W_an) : orthogonalGroup Q ≃*
      Multiplicative (Matrix ι_d ι_an R) ⋊[totallySingularMatrixSemidirectAction ι_d ι_an R]
        Matrix.GeneralLinearGroup ι_d R :=
  (totallySingularOrthogonalMulEquiv hQ hC).trans <|
    SemidirectProduct.congr (AddEquiv.toMultiplicative (LinearMap.toMatrix b_an b_rad).toAddEquiv)
      (linearEquivMatrixGL b_rad)
      (fun ψ ↦ MulEquiv.ext fun m ↦ Multiplicative.toAdd.injective <| by
        change LinearMap.toMatrix b_an b_rad (ψ.toLinearMap ∘ₗ Multiplicative.toAdd m) =
          LinearMap.toMatrix b_rad b_rad ψ.toLinearMap *
            LinearMap.toMatrix b_an b_rad (Multiplicative.toAdd m)
        exact LinearMap.toMatrix_comp b_an b_rad b_rad ψ.toLinearMap (Multiplicative.toAdd m))

/-- Explicit components of `totallySingularOrthogonalMatrixMulEquiv`. -/
theorem totallySingularOrthogonalMatrixMulEquiv_def [CharP R 2] (hQ : Q.polarBilin = 0)
    (hC : IsCompl Q.radical W_an) {ι_d ι_an : Type*} [Fintype ι_d] [DecidableEq ι_d]
    [Fintype ι_an] [DecidableEq ι_an] (b_rad : Module.Basis ι_d R Q.radical)
    (b_an : Module.Basis ι_an R W_an) (g : orthogonalGroup Q) :
    (totallySingularOrthogonalMatrixMulEquiv hQ hC b_rad b_an g).left =
      Multiplicative.ofAdd (LinearMap.toMatrix b_an b_rad (totallySingularShearMap hC g)) ∧
    ((totallySingularOrthogonalMatrixMulEquiv hQ hC b_rad b_an g).right : Matrix ι_d ι_d R) =
      LinearMap.toMatrix b_rad b_rad (radicalAutHom Q g).toLinearMap := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem left_totallySingularOrthogonalMatrixMulEquiv [CharP R 2]
    (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an) {ι_d ι_an : Type*} [Fintype ι_d]
    [DecidableEq ι_d] [Fintype ι_an] [DecidableEq ι_an] (b_rad : Module.Basis ι_d R Q.radical)
    (b_an : Module.Basis ι_an R W_an) (g : orthogonalGroup Q) :
    (totallySingularOrthogonalMatrixMulEquiv hQ hC b_rad b_an g).left =
      Multiplicative.ofAdd (LinearMap.toMatrix b_an b_rad (totallySingularShearMap hC g)) := by rfl

@[simp, grind =] theorem right_totallySingularOrthogonalMatrixMulEquiv_val [CharP R 2]
    (hQ : Q.polarBilin = 0) (hC : IsCompl Q.radical W_an) {ι_d ι_an : Type*} [Fintype ι_d]
    [DecidableEq ι_d] [Fintype ι_an] [DecidableEq ι_an] (b_rad : Module.Basis ι_d R Q.radical)
    (b_an : Module.Basis ι_an R W_an) (g : orthogonalGroup Q) :
    ((totallySingularOrthogonalMatrixMulEquiv hQ hC b_rad b_an g).right : Matrix ι_d ι_d R) =
      LinearMap.toMatrix b_rad b_rad (radicalAutHom Q g).toLinearMap := by rfl

end TotallySingularSemidirect

section TotallySingularFinDimensional

variable {K W : Type*} [Field K] [CharP K 2] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Finite-dimensional `Fin d` / `Fin (s - d)` matrix specialization of the totally singular
orthogonal group decomposition for `dim_K W = s` and `dim_K Q.radical = d`. -/
noncomputable def totallySingularOrthogonalFinMatrixMulEquiv {Q : QuadraticForm K W}
    (hQ : Q.polarBilin = 0) {s d : ℕ} (hs : Module.finrank K W = s)
    (hd : Module.finrank K Q.radical = d) :
    orthogonalGroup Q ≃* Multiplicative (Matrix (Fin d) (Fin (s - d)) K) ⋊[
        totallySingularMatrixSemidirectAction (Fin d) (Fin (s - d)) K]
      Matrix.GeneralLinearGroup (Fin d) K :=
  let W_an : Submodule K W := Q.radical.exists_isCompl.choose
  have hC : IsCompl Q.radical W_an := Q.radical.exists_isCompl.choose_spec
  have hdim : Module.finrank K W_an = s - d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q.radical W_an
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hs, hd] at hsum; omega
  totallySingularOrthogonalMatrixMulEquiv hQ hC
    (Module.finBasisOfFinrankEq K Q.radical hd) (Module.finBasisOfFinrankEq K W_an hdim)

end TotallySingularFinDimensional

/-! ### Part 3: Grove's lift theorem for nondefective degenerate spaces -/

section GroveCompression

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  {Q : QuadraticForm R W} {W₁ : Submodule R W}

/-- In characteristic `2`, when `Q.radical = ⊥`, every `g ∈ orthogonalGroup Q` fixes
`Q.polarBilin.ker` pointwise. -/
theorem apply_eq_self_of_mem_ker_polarBilin_of_radical_eq_bot [CharP R 2]
    (hrad : Q.radical = ⊥) (g : orthogonalGroup Q) {r : W} (hr : r ∈ Q.polarBilin.ker) :
    (g : W ≃ₗ[R] W) r = r := by
  have hgr : (g : W ≃ₗ[R] W) r ∈ Q.polarBilin.ker := by
    rw [← map_ker_polarBilin_orthogonalGroup g]; exact Submodule.mem_map_of_mem hr
  exact congrArg Subtype.val <| (injective_restrict_ker_polarBilin_iff_radical_eq_bot.mpr hrad)
    (show Q.restrict Q.polarBilin.ker ⟨(g : W ≃ₗ[R] W) r, hgr⟩ =
      Q.restrict Q.polarBilin.ker ⟨r, hr⟩ from map_app_of_mem_orthogonalGroup g.2 r)

private noncomputable def groveCompressedLinearMap (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) : W₁ →ₗ[R] W₁ :=
  W₁.projectionOnto Q.polarBilin.ker hW₁ ∘ₗ (g : W ≃ₗ[R] W).toLinearMap ∘ₗ W₁.subtype

private lemma groveCompressedLinearMap_one (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    groveCompressedLinearMap hW₁ 1 = LinearMap.id := by
  ext w; simp [groveCompressedLinearMap, Submodule.projectionOnto_apply_left hW₁ w]

private lemma groveCompressedLinearMap_mul (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g₁ g₂ : orthogonalGroup Q) : groveCompressedLinearMap hW₁ (g₁ * g₂) =
      groveCompressedLinearMap hW₁ g₁ ∘ₗ groveCompressedLinearMap hW₁ g₂ := by
  ext w
  have hsplit := Submodule.projection_add_projection_eq_self hW₁ ((g₂ : W ≃ₗ[R] W) w)
  set w₂ : W₁ := W₁.projectionOnto Q.polarBilin.ker hW₁ ((g₂ : W ≃ₗ[R] W) w)
  set r₂ : W := Q.polarBilin.ker.projection W₁ hW₁.symm ((g₂ : W ≃ₗ[R] W) w)
  have hg₁r₂ : (g₁ : W ≃ₗ[R] W) r₂ ∈ Q.polarBilin.ker := by
    rw [← map_ker_polarBilin_orthogonalGroup g₁]
    exact Submodule.mem_map_of_mem
      (Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ((g₂ : W ≃ₗ[R] W) w)).2
  have hsplit' : (w₂ : W) + r₂ = (g₂ : W ≃ₗ[R] W) w := hsplit
  change (W₁.projectionOnto Q.polarBilin.ker hW₁ ((g₁ : W ≃ₗ[R] W) ((g₂ : W ≃ₗ[R] W) w)) : W) =
    (W₁.projectionOnto Q.polarBilin.ker hW₁ ((g₁ : W ≃ₗ[R] W) w₂) : W)
  rw [← hsplit', map_add, map_add, Submodule.projectionOnto_apply_of_mem_right hW₁ hg₁r₂, add_zero]

/-- Compression of `g ∈ orthogonalGroup Q` along `hW₁ : IsCompl W₁ Q.polarBilin.ker` into
`LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin`. -/
noncomputable def groveSymplecticHom (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    orthogonalGroup Q →* LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin where
  toFun g :=
    ⟨LinearEquiv.ofLinearMap (groveCompressedLinearMap hW₁ g) (groveCompressedLinearMap hW₁ g⁻¹)
        (by rw [← groveCompressedLinearMap_mul, mul_inv_cancel, groveCompressedLinearMap_one])
        (by rw [← groveCompressedLinearMap_mul, inv_mul_cancel, groveCompressedLinearMap_one]),
      LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun x y ↦ by
        set rx := Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ((g : W ≃ₗ[R] W) x)
        set ry := Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ((g : W ≃ₗ[R] W) y)
        have hx : (groveCompressedLinearMap hW₁ g x : W) + (rx : W) = (g : W ≃ₗ[R] W) x :=
          Submodule.projection_add_projection_eq_self hW₁ ((g : W ≃ₗ[R] W) x)
        have hy : (groveCompressedLinearMap hW₁ g y : W) + (ry : W) = (g : W ≃ₗ[R] W) y :=
          Submodule.projection_add_projection_eq_self hW₁ ((g : W ≃ₗ[R] W) y)
        have hrx (z : W) : Q.polarBilin (rx : W) z = 0 :=
          LinearMap.congr_fun (LinearMap.mem_ker.mp rx.2) z
        have hry (z : W) : Q.polarBilin z (ry : W) = 0 := by
          rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp ry.2) z
        change (Q.restrict W₁).polarBilin (groveCompressedLinearMap hW₁ g x)
          (groveCompressedLinearMap hW₁ g y) = (Q.restrict W₁).polarBilin x y
        simp only [polarBilin_restrict, LinearMap.domRestrict₁₂_apply]
        have hpol := polar_apply_of_mem_orthogonalGroup g.2 (x : W) (y : W)
        rw [← polarBilin_apply_apply, ← polarBilin_apply_apply, ← hx, ← hy] at hpol
        simpa only [map_add, LinearMap.add_apply, hrx, hry, add_zero, zero_add] using hpol⟩
  map_one' := Subtype.ext <| LinearEquiv.ext <|
    LinearMap.congr_fun (groveCompressedLinearMap_one hW₁)
  map_mul' g₁ g₂ := Subtype.ext <| LinearEquiv.ext <|
    LinearMap.congr_fun (groveCompressedLinearMap_mul hW₁ g₁ g₂)

/-- Explicit evaluation of `groveSymplecticHom` via `Submodule.projectionOnto`. -/
theorem groveSymplecticHom_def (hW₁ : IsCompl W₁ Q.polarBilin.ker) (g : orthogonalGroup Q)
    (w : W₁) : (groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w =
      W₁.projectionOnto Q.polarBilin.ker hW₁ ((g : W ≃ₗ[R] W) w) := by rfl

@[simp, grind =] theorem groveSymplecticHom_apply (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) (w : W₁) : (groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w =
      W₁.projectionOnto Q.polarBilin.ker hW₁ ((g : W ≃ₗ[R] W) w) := by rfl

/-- Polar-radical component `W₁ →ₗ[R] Q.polarBilin.ker` of `g : orthogonalGroup Q` along `hW₁`. -/
noncomputable def groveRadicalMap (hW₁ : IsCompl W₁ Q.polarBilin.ker) (g : orthogonalGroup Q) :
    W₁ →ₗ[R] Q.polarBilin.ker :=
  Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ∘ₗ (g : W ≃ₗ[R] W).toLinearMap ∘ₗ W₁.subtype

/-- Explicit definition of `groveRadicalMap`. -/
theorem groveRadicalMap_def (hW₁ : IsCompl W₁ Q.polarBilin.ker) (g : orthogonalGroup Q) :
    groveRadicalMap hW₁ g =
      Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ∘ₗ (g : W ≃ₗ[R] W).toLinearMap ∘ₗ W₁.subtype := by
  rfl

@[simp, grind =] theorem groveRadicalMap_apply (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) (w : W₁) :
    groveRadicalMap hW₁ g w = Q.polarBilin.ker.projectionOnto W₁ hW₁.symm ((g : W ≃ₗ[R] W) w) := by
  rfl

/-- Decomposition of `g : orthogonalGroup Q` on `w : W₁` into symplectic and polar-radical parts. -/
theorem apply_coe_eq_groveSymplecticHom_add_groveRadicalMap (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) (w : W₁) : (g : W ≃ₗ[R] W) w =
      ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W) + (groveRadicalMap hW₁ g w : W) :=
  (Submodule.projection_add_projection_eq_self hW₁ ((g : W ≃ₗ[R] W) w)).symm

end GroveCompression

section GroveTheoremCharTwo

variable {R W : Type*} [CommRing R] [CharP R 2] [AddCommGroup W] [Module R W]

/-- Grove's admissible subgroup of `LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin`,
cut out by `∀ w : W₁, Q (τ w) + Q w ∈ Q '' (Q.polarBilin.ker : Set W)`. -/
def groveAdmissibleSpSubgroup (Q : QuadraticForm R W) (W₁ : Submodule R W) :
    Subgroup (LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) where
  carrier := {τ | ∀ w : W₁,
    Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) ∈ Q '' (Q.polarBilin.ker : Set W)}
  one_mem' w := ⟨0, Q.polarBilin.ker.zero_mem, by simp [add_self_eq_zero_of_charTwo R]⟩
  mul_mem' {τ₁ τ₂} h₁ h₂ w := by
    obtain ⟨r₁, hr₁, hQr₁⟩ := h₁ ((τ₂ : W₁ ≃ₗ[R] W₁) w)
    obtain ⟨r₂, hr₂, hQr₂⟩ := h₂ w
    refine ⟨r₁ + r₂, Q.polarBilin.ker.add_mem hr₁ hr₂, ?_⟩
    rw [map_add_of_mem_ker_polarBilin hr₁ r₂, hQr₁, hQr₂]
    calc
      (Q ((τ₁ : W₁ ≃ₗ[R] W₁) ((τ₂ : W₁ ≃ₗ[R] W₁) w) : W) + Q ((τ₂ : W₁ ≃ₗ[R] W₁) w : W)) +
          (Q ((τ₂ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W)) =
        Q ((τ₁ : W₁ ≃ₗ[R] W₁) ((τ₂ : W₁ ≃ₗ[R] W₁) w) : W) +
          (Q ((τ₂ : W₁ ≃ₗ[R] W₁) w : W) + Q ((τ₂ : W₁ ≃ₗ[R] W₁) w : W)) + Q (w : W) := by ring
      _ = Q (((τ₁ * τ₂ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) :
            W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) := by
        rw [add_self_eq_zero_of_charTwo R, add_zero]; rfl
  inv_mem' {τ} hτ w := by
    let τ_inv : W₁ ≃ₗ[R] W₁ :=
      ((τ⁻¹ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) : W₁ ≃ₗ[R] W₁)
    obtain ⟨r, hr, hQr⟩ := hτ (τ_inv w)
    have hcancel : (τ : W₁ ≃ₗ[R] W₁) (τ_inv w) = w := (τ : W₁ ≃ₗ[R] W₁).apply_symm_apply w
    exact ⟨r, hr, hQr.trans (by rw [hcancel, add_comm])⟩

/-- Explicit carrier description of `groveAdmissibleSpSubgroup`. -/
theorem groveAdmissibleSpSubgroup_def (Q : QuadraticForm R W) (W₁ : Submodule R W) :
    (groveAdmissibleSpSubgroup Q W₁ :
      Set (LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin)) =
      {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin | ∀ w : W₁,
        Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) ∈ Q '' (Q.polarBilin.ker : Set W)} := by rfl

variable {Q : QuadraticForm R W} {W₁ : Submodule R W}

@[simp, grind =] theorem mem_groveAdmissibleSpSubgroup_iff
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin} :
    τ ∈ groveAdmissibleSpSubgroup Q W₁ ↔
      ∀ w : W₁, Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) ∈ Q '' (Q.polarBilin.ker : Set W) :=
  Iff.rfl

/-- In characteristic `2`, when `Q.radical = ⊥`, `groveSymplecticHom hW₁` is injective. -/
theorem groveSymplecticHom_injective (hrad : Q.radical = ⊥) (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    Function.Injective (groveSymplecticHom hW₁) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg; rw [MonoidHom.mem_ker] at hg
  refine Subgroup.mem_bot.mpr <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
  obtain ⟨w, hw, r, hr, rfl⟩ :=
    Submodule.mem_sup.mp (hW₁.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hgw : (g : W ≃ₗ[R] W) w = w := by
    have hsplit := apply_coe_eq_groveSymplecticHom_add_groveRadicalMap hW₁ g ⟨w, hw⟩
    rw [hg] at hsplit
    change (g : W ≃ₗ[R] W) w = w + (groveRadicalMap hW₁ g ⟨w, hw⟩ : W) at hsplit
    have hQg := map_app_of_mem_orthogonalGroup g.2 w
    rw [hsplit, map_add_of_mem_ker_polarBilin_right w (groveRadicalMap hW₁ g ⟨w, hw⟩).2] at hQg
    have hrad0 : groveRadicalMap hW₁ g ⟨w, hw⟩ = 0 :=
      (anisotropic_restrict_ker_polarBilin_iff_radical_eq_bot.mpr hrad) _
        (add_left_cancel (hQg.trans (add_zero (Q w)).symm))
    simpa [hrad0] using hsplit
  rw [map_add, hgw, apply_eq_self_of_mem_ker_polarBilin_of_radical_eq_bot hrad g hr]; rfl

/-- Every orthogonal automorphism of `Q` compresses into `groveAdmissibleSpSubgroup Q W₁`. -/
theorem groveSymplecticHom_mem_groveAdmissibleSpSubgroup (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) : groveSymplecticHom hW₁ g ∈ groveAdmissibleSpSubgroup Q W₁ := by
  intro w; refine ⟨(groveRadicalMap hW₁ g w : W), (groveRadicalMap hW₁ g w).2, ?_⟩
  have hQg := map_app_of_mem_orthogonalGroup g.2 w
  rw [apply_coe_eq_groveSymplecticHom_add_groveRadicalMap hW₁ g w,
    map_add_of_mem_ker_polarBilin_right _ (groveRadicalMap hW₁ g w).2] at hQg
  calc
    Q (groveRadicalMap hW₁ g w : W) =
        (Q ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W) +
          Q ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W)) +
          Q (groveRadicalMap hW₁ g w : W) := by rw [add_self_eq_zero_of_charTwo R, zero_add]
    _ = Q ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W) +
          (Q ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W) +
            Q (groveRadicalMap hW₁ g w : W)) := by ring
    _ = Q ((groveSymplecticHom hW₁ g : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) := by rw [hQg]

private lemma exists_ker_polarBilin_eq_of_mem_groveAdmissibleSpSubgroup
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin}
    (hτ : τ ∈ groveAdmissibleSpSubgroup Q W₁) (w : W₁) :
    ∃ r : Q.polarBilin.ker, Q (r : W) = Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) :=
  let ⟨r, hr, hQr⟩ := hτ w; ⟨⟨r, hr⟩, hQr⟩

private noncomputable def groveLiftLinearMap (hrad : Q.radical = ⊥)
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin}
    (hτ : τ ∈ groveAdmissibleSpSubgroup Q W₁) : W₁ →ₗ[R] Q.polarBilin.ker where
  toFun w := (exists_ker_polarBilin_eq_of_mem_groveAdmissibleSpSubgroup hτ w).choose
  map_add' w₁ w₂ := by
    apply injective_restrict_ker_polarBilin_iff_radical_eq_bot.mpr hrad
    let hex := exists_ker_polarBilin_eq_of_mem_groveAdmissibleSpSubgroup hτ
    change Q (((hex (w₁ + w₂)).choose : W)) = Q (((hex w₁).choose : W) + ((hex w₂).choose : W))
    rw [(hex (w₁ + w₂)).choose_spec, map_add_of_mem_ker_polarBilin ((hex w₁).choose).2,
      (hex w₁).choose_spec, (hex w₂).choose_spec]
    have hpol : Q.polarBilin ((τ : W₁ ≃ₗ[R] W₁) w₁ : W) ((τ : W₁ ≃ₗ[R] W₁) w₂ : W) =
        Q.polarBilin (w₁ : W) (w₂ : W) := by
      simpa only [polarBilin_restrict, LinearMap.domRestrict₁₂_apply] using
        (LinearMap.BilinForm.mem_isometryGroup_iff.mp τ.2) w₁ w₂
    have h1 : Q ((τ : W₁ ≃ₗ[R] W₁) (w₁ + w₂) : W) = Q ((τ : W₁ ≃ₗ[R] W₁) w₁ : W) +
        Q ((τ : W₁ ≃ₗ[R] W₁) w₂ : W) + Q.polarBilin (w₁ : W) (w₂ : W) := by
      rw [map_add, Submodule.coe_add, QuadraticMap.map_add Q, ← polarBilin_apply_apply, hpol]
    have h2 : Q ((w₁ + w₂ : W₁) : W) =
        Q (w₁ : W) + Q (w₂ : W) + Q.polarBilin (w₁ : W) (w₂ : W) := by
      rw [Submodule.coe_add, QuadraticMap.map_add Q, ← polarBilin_apply_apply]
    rw [h1, h2]
    calc
      (Q ((τ : W₁ ≃ₗ[R] W₁) w₁ : W) + Q ((τ : W₁ ≃ₗ[R] W₁) w₂ : W) +
          Q.polarBilin (w₁ : W) (w₂ : W)) +
          (Q (w₁ : W) + Q (w₂ : W) + Q.polarBilin (w₁ : W) (w₂ : W)) =
        (Q ((τ : W₁ ≃ₗ[R] W₁) w₁ : W) + Q (w₁ : W)) +
          (Q ((τ : W₁ ≃ₗ[R] W₁) w₂ : W) + Q (w₂ : W)) +
          (Q.polarBilin (w₁ : W) (w₂ : W) + Q.polarBilin (w₁ : W) (w₂ : W)) := by ring
      _ = (Q ((τ : W₁ ≃ₗ[R] W₁) w₁ : W) + Q (w₁ : W)) +
            (Q ((τ : W₁ ≃ₗ[R] W₁) w₂ : W) + Q (w₂ : W)) := by
        rw [add_self_eq_zero_of_charTwo R, add_zero]
  map_smul' c w := by
    apply injective_restrict_ker_polarBilin_iff_radical_eq_bot.mpr hrad
    let hex := exists_ker_polarBilin_eq_of_mem_groveAdmissibleSpSubgroup hτ
    change Q (((hex (c • w)).choose : W)) = Q (c • ((hex w).choose : W))
    have h1 : Q ((τ : W₁ ≃ₗ[R] W₁) (c • w) : W) = (c * c) • Q ((τ : W₁ ≃ₗ[R] W₁) w : W) := by
      rw [map_smul, Submodule.coe_smul, QuadraticMap.map_smul]
    have h2 : Q ((c • w : W₁) : W) = (c * c) • Q (w : W) := by
      rw [Submodule.coe_smul, QuadraticMap.map_smul]
    rw [(hex (c • w)).choose_spec, h1, h2, QuadraticMap.map_smul, (hex w).choose_spec, smul_add]

private noncomputable def groveOrthogonalLiftLinearEquiv (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin}
    (hτ : τ ∈ groveAdmissibleSpSubgroup Q W₁) : W ≃ₗ[R] W :=
  let E : (W₁ × Q.polarBilin.ker) ≃ₗ[R] (W₁ × Q.polarBilin.ker) :=
    { toFun := fun p ↦ ((τ : W₁ ≃ₗ[R] W₁) p.1, groveLiftLinearMap hrad hτ p.1 + p.2)
      invFun := fun p ↦ ((τ : W₁ ≃ₗ[R] W₁).symm p.1,
        p.2 - groveLiftLinearMap hrad hτ ((τ : W₁ ≃ₗ[R] W₁).symm p.1))
      map_add' := fun _ _ ↦ by ext <;> simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  (W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁).symm.trans
    (E.trans (W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁))

private noncomputable def groveOrthogonalLift (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin}
    (hτ : τ ∈ groveAdmissibleSpSubgroup Q W₁) : orthogonalGroup Q :=
  ⟨groveOrthogonalLiftLinearEquiv hrad hW₁ hτ, mem_orthogonalGroup_iff.mpr fun x ↦ by
    let e := W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁
    let μ := groveLiftLinearMap hrad hτ
    let τe : W₁ ≃ₗ[R] W₁ := (τ : W₁ ≃ₗ[R] W₁)
    set p := e.symm x
    have hx : x = (p.1 : W) + (p.2 : W) := by
      simpa [e, p, Submodule.coe_prodEquivOfIsCompl'] using (e.apply_symm_apply x).symm
    have hμ : Q (μ p.1 : W) = Q (τe p.1 : W) + Q (p.1 : W) :=
      (exists_ker_polarBilin_eq_of_mem_groveAdmissibleSpSubgroup hτ p.1).choose_spec
    change Q (e (τe p.1, μ p.1 + p.2)) = Q x
    rw [Submodule.coe_prodEquivOfIsCompl',
      map_add_of_mem_ker_polarBilin_right (τe p.1 : W) (μ p.1 + p.2).2,
      Submodule.coe_add, map_add_of_mem_ker_polarBilin (μ p.1).2, hμ, hx,
      map_add_of_mem_ker_polarBilin_right (p.1 : W) p.2.2]
    calc
      Q (τe p.1 : W) + (Q (τe p.1 : W) + Q (p.1 : W) + Q (p.2 : W)) =
        (Q (τe p.1 : W) + Q (τe p.1 : W)) + (Q (p.1 : W) + Q (p.2 : W)) := by ring
      _ = Q (p.1 : W) + Q (p.2 : W) := by rw [add_self_eq_zero_of_charTwo R, zero_add]⟩

private lemma groveSymplecticHom_groveOrthogonalLift (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    {τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin}
    (hτ : τ ∈ groveAdmissibleSpSubgroup Q W₁) :
    groveSymplecticHom hW₁ (groveOrthogonalLift hrad hW₁ hτ) = τ := by
  refine Subtype.ext <| LinearEquiv.ext fun w ↦ ?_
  rw [groveSymplecticHom_def]
  change W₁.projectionOnto Q.polarBilin.ker hW₁
    (W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁
      ((τ : W₁ ≃ₗ[R] W₁) ((W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁).symm w).1,
        groveLiftLinearMap hrad hτ ((W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁).symm w).1 +
          ((W₁.prodEquivOfIsCompl Q.polarBilin.ker hW₁).symm w).2)) = (τ : W₁ ≃ₗ[R] W₁) w
  rw [Submodule.prodEquivOfIsCompl_symm_apply, Submodule.projectionOnto_apply_left hW₁ w,
    Submodule.projectionOnto_apply_right hW₁.symm w, Submodule.coe_prodEquivOfIsCompl',
    map_add, Submodule.projectionOnto_apply_left hW₁, Submodule.projectionOnto_apply_right hW₁,
    add_zero]

/-- **Grove's exact lift theorem for nondefective degenerate quadratic spaces.**
Over `R` of characteristic `2`, let `Q.radical = ⊥` and `hW₁ : IsCompl W₁ Q.polarBilin.ker`. Then
`τ ∈ LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin` lifts uniquely to
`orthogonalGroup Q` iff `∀ w : W₁, Q (τ w) + Q w ∈ Q '' (Q.polarBilin.ker : Set W)`. -/
theorem existsUnique_orthogonalGroup_groveSymplecticHom_eq (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) :
    (∃! g : orthogonalGroup Q, groveSymplecticHom hW₁ g = τ) ↔
      ∀ w : W₁, Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W) ∈ Q '' (Q.polarBilin.ker : Set W) := by
  refine ⟨fun ⟨g, hg, _⟩ ↦ hg ▸ groveSymplecticHom_mem_groveAdmissibleSpSubgroup hW₁ g, fun hτ ↦ ?_⟩
  have hτ' : τ ∈ groveAdmissibleSpSubgroup Q W₁ := mem_groveAdmissibleSpSubgroup_iff.mpr hτ
  exact ⟨groveOrthogonalLift hrad hW₁ hτ', groveSymplecticHom_groveOrthogonalLift hrad hW₁ hτ',
    fun g hg ↦ groveSymplecticHom_injective hrad hW₁
      (hg.trans (groveSymplecticHom_groveOrthogonalLift hrad hW₁ hτ').symm)⟩

/-- When `Q.radical = ⊥` in characteristic `2`, `(groveSymplecticHom hW₁).range` equals
`groveAdmissibleSpSubgroup Q W₁`. -/
theorem range_groveSymplecticHom_eq_groveAdmissibleSpSubgroup (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker) :
    (groveSymplecticHom hW₁).range = groveAdmissibleSpSubgroup Q W₁ := by
  ext τ
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ groveSymplecticHom_mem_groveAdmissibleSpSubgroup hW₁ g,
    fun hτ ↦ ⟨groveOrthogonalLift hrad hW₁ hτ, groveSymplecticHom_groveOrthogonalLift hrad hW₁ hτ⟩⟩

/-- **Grove's isomorphism for nondefective degenerate quadratic spaces.**
In characteristic `2`, when `Q.radical = ⊥` and `hW₁ : IsCompl W₁ Q.polarBilin.ker`,
`groveSymplecticHom hW₁` restricts to a group isomorphism onto `groveAdmissibleSpSubgroup Q W₁`. -/
noncomputable def groveOrthogonalMulEquiv (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker) : orthogonalGroup Q ≃* groveAdmissibleSpSubgroup Q W₁ where
  toFun g := ⟨groveSymplecticHom hW₁ g, groveSymplecticHom_mem_groveAdmissibleSpSubgroup hW₁ g⟩
  invFun τ := groveOrthogonalLift hrad hW₁ τ.2
  left_inv g := groveSymplecticHom_injective hrad hW₁
    (groveSymplecticHom_groveOrthogonalLift hrad hW₁
      (groveSymplecticHom_mem_groveAdmissibleSpSubgroup hW₁ g))
  right_inv τ := Subtype.ext (groveSymplecticHom_groveOrthogonalLift hrad hW₁ τ.2)
  map_mul' g₁ g₂ := Subtype.ext (map_mul (groveSymplecticHom hW₁) g₁ g₂)

/-- Underlying symplectic automorphism of `groveOrthogonalMulEquiv`. -/
theorem groveOrthogonalMulEquiv_def (hrad : Q.radical = ⊥) (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (g : orthogonalGroup Q) : (groveOrthogonalMulEquiv hrad hW₁ g :
      LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) =
      groveSymplecticHom hW₁ g := by rfl

@[simp, grind =] theorem coe_groveOrthogonalMulEquiv_apply (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker) (g : orthogonalGroup Q) :
    (groveOrthogonalMulEquiv hrad hW₁ g :
      LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) =
      groveSymplecticHom hW₁ g := by rfl

@[simp, grind =] theorem groveSymplecticHom_groveOrthogonalMulEquiv_symm (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker) (τ : groveAdmissibleSpSubgroup Q W₁) :
    groveSymplecticHom hW₁ ((groveOrthogonalMulEquiv hrad hW₁).symm τ) =
      (τ : LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin) :=
  congrArg Subtype.val ((groveOrthogonalMulEquiv hrad hW₁).apply_symm_apply τ)

/-- When `Q.restrict Q.polarBilin.ker` is surjective onto `R`, every symplectic automorphism of
`W₁` is admissible. -/
theorem groveAdmissibleSpSubgroup_eq_top_of_surjective (W₁ : Submodule R W)
    (hsurj : Function.Surjective (Q.restrict Q.polarBilin.ker)) :
    groveAdmissibleSpSubgroup Q W₁ = ⊤ :=
  eq_top_iff.mpr fun τ _ w ↦
    let ⟨r, hr⟩ := hsurj (Q ((τ : W₁ ≃ₗ[R] W₁) w : W) + Q (w : W)); ⟨(r : W), r.2, hr⟩

/-- When `Q.radical = ⊥` and `Q.restrict Q.polarBilin.ker` is surjective onto `R`,
`orthogonalGroup Q` is isomorphic to `(Q.restrict W₁).polarBilin`'s isometry group. -/
noncomputable def groveOrthogonalFullSpMulEquiv (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (hsurj : Function.Surjective (Q.restrict Q.polarBilin.ker)) :
    orthogonalGroup Q ≃* LinearMap.BilinForm.isometryGroup (Q.restrict W₁).polarBilin :=
  (groveOrthogonalMulEquiv hrad hW₁).trans
    ((MulEquiv.subgroupCongr (groveAdmissibleSpSubgroup_eq_top_of_surjective W₁ hsurj)).trans
      Subgroup.topEquiv)

@[simp, grind =] theorem groveOrthogonalFullSpMulEquiv_apply (hrad : Q.radical = ⊥)
    (hW₁ : IsCompl W₁ Q.polarBilin.ker)
    (hsurj : Function.Surjective (Q.restrict Q.polarBilin.ker)) (g : orthogonalGroup Q) :
    groveOrthogonalFullSpMulEquiv hrad hW₁ hsurj g = groveSymplecticHom hW₁ g := by rfl

end GroveTheoremCharTwo

/-! ### Part 4: Concrete `ZMod 2` benchmark checks -/

section ZModTwoBenchmarks

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Nondefective degenerate form `Q(x) = x 0 * x 1 + x 2 ^ 2` on `Fin 3 → ZMod 2`. -/
def charTwoNondefectiveFormThree : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 3) (1 : Fin 3) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 3) (2 : Fin 3)

/-- Explicit definition of `charTwoNondefectiveFormThree`. -/
theorem charTwoNondefectiveFormThree_def : charTwoNondefectiveFormThree =
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 3) (1 : Fin 3) +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 3) (2 : Fin 3) := by rfl

@[simp, grind =] theorem charTwoNondefectiveFormThree_apply (x : Fin 3 → ZMod 2) :
    charTwoNondefectiveFormThree x = x 0 * x 1 + x 2 ^ 2 := by
  rw [charTwoNondefectiveFormThree_def, add_apply, QuadraticMap.proj_apply,
    QuadraticMap.proj_apply, _root_.sq]

/-- The polar radical of `charTwoNondefectiveFormThree` is `ZMod 2 ∙ ![0, 0, 1]`. -/
theorem ker_polarBilin_charTwoNondefectiveFormThree :
    charTwoNondefectiveFormThree.polarBilin.ker = ZMod 2 ∙ (![0, 0, 1] : Fin 3 → ZMod 2) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hx
    have h0 := LinearMap.congr_fun hx ![0, 1, 0]
    have h1 := LinearMap.congr_fun hx ![1, 0, 0]
    simp only [polarBilin_apply_apply, polar, charTwoNondefectiveFormThree_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LinearMap.zero_apply] at h0 h1
    have hx0 : x 0 = 0 := by revert h0; generalize x 0 = a, x 1 = b, x 2 = c; decide +revert
    have hx1 : x 1 = 0 := by revert h1; generalize x 0 = a, x 1 = b, x 2 = c; decide +revert
    refine Submodule.mem_span_singleton.mpr ⟨x 2, ?_⟩; ext i; fin_cases i <;> simp [hx0, hx1]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
    simp only [polarBilin_apply_apply, polar, charTwoNondefectiveFormThree_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LinearMap.zero_apply]
    generalize y 0 = a, y 1 = b, y 2 = c; decide +revert

/-- The polar radical of `charTwoNondefectiveFormThree` has dimension `1`. -/
theorem finrank_ker_polarBilin_charTwoNondefectiveFormThree :
    Module.finrank (ZMod 2) charTwoNondefectiveFormThree.polarBilin.ker = 1 := by
  rw [ker_polarBilin_charTwoNondefectiveFormThree, finrank_span_singleton]
  intro h; have h2 := congrFun h 2; simp at h2

/-- `charTwoNondefectiveFormThree` is nondefective: its quadratic radical is `⊥`. -/
theorem radical_charTwoNondefectiveFormThree : charTwoNondefectiveFormThree.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  obtain ⟨hker, hQx⟩ := mem_radical_iff_mem_ker_polarBilin_and_apply_eq_zero.mp hx
  rw [ker_polarBilin_charTwoNondefectiveFormThree, Submodule.mem_span_singleton] at hker
  obtain ⟨c, rfl⟩ := hker; rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp_all

/-- The coordinate plane `x 2 = 0` inside `Fin 3 → ZMod 2`. -/
def charTwoSymplecticPlaneThree : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  LinearMap.ker (LinearMap.proj (2 : Fin 3))

/-- Explicit definition of `charTwoSymplecticPlaneThree`. -/
theorem charTwoSymplecticPlaneThree_def :
    charTwoSymplecticPlaneThree = LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by rfl

@[simp, grind =] theorem mem_charTwoSymplecticPlaneThree_iff (x : Fin 3 → ZMod 2) :
    x ∈ charTwoSymplecticPlaneThree ↔ x 2 = 0 := Iff.rfl

/-- `charTwoSymplecticPlaneThree` complements `charTwoNondefectiveFormThree.polarBilin.ker`. -/
theorem isCompl_charTwoSymplecticPlaneThree :
    IsCompl charTwoSymplecticPlaneThree charTwoNondefectiveFormThree.polarBilin.ker := by
  rw [ker_polarBilin_charTwoNondefectiveFormThree]
  refine IsCompl.of_eq (eq_bot_iff.mpr fun x hx ↦ ?_) (eq_top_iff.mpr fun x _ ↦ ?_)
  · rcases Submodule.mem_inf.mp hx with ⟨hx1, hspan⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have hc : c = 0 := by simpa [mem_charTwoSymplecticPlaneThree_iff] using hx1
    simp [hc]
  · have hx : x = ![x 0, x 1, 0] + x 2 • (![0, 0, 1] : Fin 3 → ZMod 2) := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact Submodule.add_mem_sup (by simp)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- On `charTwoNondefectiveFormThree`, every symplectic automorphism of
`charTwoSymplecticPlaneThree` lifts uniquely to `orthogonalGroup charTwoNondefectiveFormThree`. -/
theorem forall_existsUnique_groveSymplecticHom_charTwoNondefectiveFormThree
    (τ : LinearMap.BilinForm.isometryGroup
      (charTwoNondefectiveFormThree.restrict charTwoSymplecticPlaneThree).polarBilin) :
    ∃! g : orthogonalGroup charTwoNondefectiveFormThree,
      groveSymplecticHom isCompl_charTwoSymplecticPlaneThree g = τ := by
  rw [existsUnique_orthogonalGroup_groveSymplecticHom_eq radical_charTwoNondefectiveFormThree
    isCompl_charTwoSymplecticPlaneThree]; intro w
  set a : ZMod 2 := charTwoNondefectiveFormThree
    ((τ : charTwoSymplecticPlaneThree ≃ₗ[ZMod 2] charTwoSymplecticPlaneThree) w : Fin 3 → ZMod 2) +
    charTwoNondefectiveFormThree (w : Fin 3 → ZMod 2)
  refine ⟨a • (![0, 0, 1] : Fin 3 → ZMod 2), ?_, ?_⟩
  · rw [ker_polarBilin_charTwoNondefectiveFormThree]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [charTwoNondefectiveFormThree_apply]
    rcases zmod2_eq_zero_or_one a with ha | ha <;> simp [ha]

/-- Totally singular form `Q(x) = x 0 ^ 2 + x 1 ^ 2` on `Fin 2 → ZMod 2`. -/
def charTwoTotallySingularFormTwo : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (0 : Fin 2) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (1 : Fin 2) (1 : Fin 2)

/-- Explicit definition of `charTwoTotallySingularFormTwo`. -/
theorem charTwoTotallySingularFormTwo_def : charTwoTotallySingularFormTwo =
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (0 : Fin 2) +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (1 : Fin 2) (1 : Fin 2) := by rfl

@[simp, grind =] theorem charTwoTotallySingularFormTwo_apply (x : Fin 2 → ZMod 2) :
    charTwoTotallySingularFormTwo x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [charTwoTotallySingularFormTwo_def, add_apply, QuadraticMap.proj_apply,
    QuadraticMap.proj_apply, _root_.sq, _root_.sq]

/-- `charTwoTotallySingularFormTwo` is totally singular: its polar bilinear form vanishes. -/
theorem polarBilin_charTwoTotallySingularFormTwo :
    charTwoTotallySingularFormTwo.polarBilin = 0 := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  simp only [polarBilin_apply_apply, polar, charTwoTotallySingularFormTwo_apply, Pi.add_apply,
    LinearMap.zero_apply]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d; decide +revert

/-- The quadratic radical of `charTwoTotallySingularFormTwo` is `ZMod 2 ∙ ![1, 1]`. -/
theorem radical_charTwoTotallySingularFormTwo :
    charTwoTotallySingularFormTwo.radical = ZMod 2 ∙ (![1, 1] : Fin 2 → ZMod 2) := by
  ext x
  rw [mem_radical_iff_of_polarBilin_eq_zero polarBilin_charTwoTotallySingularFormTwo,
    Submodule.mem_span_singleton, charTwoTotallySingularFormTwo_apply]
  constructor
  · intro hx
    have hx_eq : x 1 = x 0 := by revert hx; generalize x 0 = a, x 1 = b; decide +revert
    refine ⟨x 0, ?_⟩; ext i; fin_cases i <;> simp [hx_eq]
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one]; revert c; decide

/-- The quadratic radical of `charTwoTotallySingularFormTwo` has dimension `1`. -/
theorem finrank_radical_charTwoTotallySingularFormTwo :
    Module.finrank (ZMod 2) charTwoTotallySingularFormTwo.radical = 1 := by
  rw [radical_charTwoTotallySingularFormTwo, finrank_span_singleton]
  intro h; have h0 := congrFun h 0; simp at h0

/-- `orthogonalGroup charTwoTotallySingularFormTwo` on `Fin 2 → ZMod 2` has cardinality `2`. -/
theorem card_orthogonalGroup_charTwoTotallySingularFormTwo :
    Nat.card (orthogonalGroup charTwoTotallySingularFormTwo) = 2 := by
  have hs : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  let e := totallySingularOrthogonalFinMatrixMulEquiv
    polarBilin_charTwoTotallySingularFormTwo hs finrank_radical_charTwoTotallySingularFormTwo
  rw [Nat.card_congr e.toEquiv, SemidirectProduct.card]
  have hmat : Nat.card (Multiplicative (Matrix (Fin 1) (Fin 1) (ZMod 2))) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hmat, hgl, mul_one]

end ZModTwoBenchmarks

end QuadraticForm
