module

public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Action
public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Submodule
public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Weight
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.Admissible
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.OppositeBorel
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.PartiallyAnalytic

/-!
# Character Eigenspaces, Unipotent Invariants, and Unipotent Highest Weights

This module develops character eigenspaces of monoid representations, upper-unipotent invariants of
$\mathrm{GL}_2(K)$-representations, and the unipotent highest-weight comparison map for twisted
multi-embedding algebraic weight modules:

1. **Twisted algebra-valued torus characters**: for commutative rings `K`, `E`, a commutative
   `E`-algebra `A`, embeddings `emb : ι → (K →+* E)`, a finite subset `S : Finset ι`, an integral
   torus weight `h : (ι → ℤ) × (ι → ℤ)`, and characters `ψ₁ ψ₂ : Kˣ →* Aˣ`, we define
   `Representation.twistedAlgebraTorusChar` extending $\chi^B_{1, h_S}$ along `algebraMap E A`.
2. **Character eigenspaces, adjunction, and left exactness**: for a monoid representation
   `τ : Representation R T M` and character `χ : T →* Rˣ`, we define the $\chi$-eigenspace
   `Representation.charEigenspace`, construct the natural $R$-linear isomorphism
   `Representation.charEigenspaceEquivIntertwiningMap` identifying $M^{T = \chi}$ with
   $\mathrm{Hom}_{R[T]}(\chi, M)$, and establish functoriality and left exactness of
   `Representation.IntertwiningMap.charEigenspaceMap`.
3. **Upper-unipotent invariants and torus left exactness**: for a $\mathrm{GL}_2(K)$-representation
   `ρ : Representation E (GL (Fin 2) K) V`, we define `Representation.upperUnipotentInvariants`,
   prove stability under the diagonal split torus $T(K) \cong K^\times \times K^\times$, equip
   $V^{N(K)}$ with the induced $T(K)$-representation
   `Representation.upperUnipotentInvariantsTorusRep`, and prove functoriality and left exactness of
   `Representation.IntertwiningMap.upperUnipotentInvariantsMap`.
4. **Highest-weight monomials and comparison map**: in $\mathrm{alg}(h_S)$ and $F(\alpha, h_S)$, we
   define `Representation.highestWeightMonomial` ($P_0$) and `Representation.highestWeightTmul`
   ($1 \otimes P_0$). When $h$ is dominant on $S$, $1 \otimes P_0$ is $N(K)$-invariant of $T(K)$
   weight $\chi^{\overline{B}}_{\alpha, h_S}$, yielding the natural $E$-linear comparison map
   `Representation.highestWeightComparisonMap` which is nonzero at the identity intertwiner over
   every nontrivial commutative ring `E`.

## Main declarations

* `Representation.twistedAlgebraTorusChar`,
  `Representation.twistedAlgebraTorusChar_eq_mul_prod`.
* `Representation.charEigenspace`, `Representation.charEigenspaceEquivIntertwiningMap`,
  `Representation.IntertwiningMap.charEigenspaceMap`,
  `Representation.IntertwiningMap.charEigenspaceMap_injective`,
  `Representation.IntertwiningMap.ker_charEigenspaceMap_eq_range`.
* `Representation.upperUnipotentInvariants`,
  `Representation.apply_torusHom_mem_upperUnipotentInvariants`,
  `Representation.upperUnipotentInvariantsTorusRep`,
  `Representation.IntertwiningMap.upperUnipotentInvariantsMap`,
  `Representation.IntertwiningMap.upperUnipotentInvariantsMap_injective`,
  `Representation.IntertwiningMap.ker_upperUnipotentInvariantsMap_eq_range`.
* `Representation.highestWeightMonomial`, `Representation.highestWeightTmul`,
  `Representation.highestWeightTmul_mem_upperUnipotentInvariants`,
  `Representation.upperUnipotentInvariantsTorusRep_highestWeightTmul`,
  `Representation.highestWeightComparisonMap`,
  `Representation.highestWeightComparisonMap_comp`,
  `Representation.highestWeightComparisonMap_id_ne_zero`.
-/

open scoped TensorProduct

public section

namespace Representation

open MvPolynomial

/-! ### Twisted algebra-valued torus characters -/

section TwistedAlgebraTorusChar

variable {ι K E A : Type*} [CommRing K] [CommRing E] [CommRing A] [Algebra E A]

/-- The **twisted $A$-valued torus character** $\chi_{\psi_1, \psi_2, h_S} : K^\times \times
K^\times \to A^\times$ sending $(t_1, t_2)$ to $\psi_1(t_1)\,\psi_2(t_2)\,
\iota_A(\chi^B_{1, h_S}(t_1, t_2))$. -/
def twistedAlgebraTorusChar (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ))
    (ψ₁ ψ₂ : Kˣ →* Aˣ) : Kˣ × Kˣ →* Aˣ where
  toFun t := ψ₁ t.1 * ψ₂ t.2 *
    Units.map (algebraMap E A).toMonoidHom (upperAlgTorusChar emb S h t)
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

@[simp, grind =]
lemma twistedAlgebraTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ))
    (ψ₁ ψ₂ : Kˣ →* Aˣ) (t : Kˣ × Kˣ) :
    twistedAlgebraTorusChar emb S h ψ₁ ψ₂ t = ψ₁ t.1 * ψ₂ t.2 *
      Units.map (algebraMap E A).toMonoidHom (upperAlgTorusChar emb S h t) := by
  rfl

/-- Explicit product expansion
$\chi_{\psi_1, \psi_2, h_S}(t_1, t_2) = \psi_1(t_1)\,\psi_2(t_2)\prod_{\sigma \in S}
\iota_A(\sigma(t_1))^{h_{2,\sigma}} \iota_A(\sigma(t_2))^{h_{1,\sigma}}$ in $A^\times$. -/
theorem twistedAlgebraTorusChar_eq_mul_prod (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (ψ₁ ψ₂ : Kˣ →* Aˣ) (t : Kˣ × Kˣ) :
    twistedAlgebraTorusChar emb S h ψ₁ ψ₂ t =
      ψ₁ t.1 * ψ₂ t.2 * ∏ σ ∈ S,
        (Units.map (((algebraMap E A).comp (emb σ)).toMonoidHom) t.1 ^ h.2 σ *
          Units.map (((algebraMap E A).comp (emb σ)).toMonoidHom) t.2 ^ h.1 σ) := by
  rw [twistedAlgebraTorusChar_apply, upperAlgTorusChar_apply, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_zpow, map_zpow]
  rfl

/-- Coerced evaluation of `twistedAlgebraTorusChar` in the commutative $E$-algebra `A`. -/
theorem coe_twistedAlgebraTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (ψ₁ ψ₂ : Kˣ →* Aˣ) (t : Kˣ × Kˣ) :
    (twistedAlgebraTorusChar emb S h ψ₁ ψ₂ t : A) =
      (ψ₁ t.1 : A) * (ψ₂ t.2 : A) * ∏ σ ∈ S,
        ((Units.map (((algebraMap E A).comp (emb σ)).toMonoidHom) t.1 ^ h.2 σ : Aˣ) *
          (Units.map (((algebraMap E A).comp (emb σ)).toMonoidHom) t.2 ^ h.1 σ : Aˣ)) := by
  rw [twistedAlgebraTorusChar_eq_mul_prod, Units.val_mul, Units.val_mul, Units.coe_prod]

/-- Over the empty set of embeddings, `twistedAlgebraTorusChar` reduces to the pointwise
product `ψ₁ t.1 * ψ₂ t.2`. -/
lemma twistedAlgebraTorusChar_empty (emb : ι → (K →+* E)) (h : (ι → ℤ) × (ι → ℤ))
    (ψ₁ ψ₂ : Kˣ →* Aˣ) (t : Kˣ × Kˣ) :
    twistedAlgebraTorusChar emb ∅ h ψ₁ ψ₂ t = ψ₁ t.1 * ψ₂ t.2 := by
  simp

/-- Over `A = E` with equal characters `ψ₁ = ψ₂ = α`, `twistedAlgebraTorusChar` recovers
`twistedUpperAlgTorusChar`. -/
@[simp]
theorem twistedAlgebraTorusChar_self_eq_twistedUpperAlgTorusChar
    (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (α : Kˣ →* Eˣ) :
    twistedAlgebraTorusChar emb S h α α = twistedUpperAlgTorusChar emb S α h := by
  ext t
  simp [twistedAlgebraTorusChar_apply, twistedUpperAlgTorusChar_apply]

end TwistedAlgebraTorusChar

/-! ### Character eigenspaces, Hom-adjunction, and left exactness -/

section CharacterEigenspace

variable {R T M M₁ M₂ M₃ : Type*} [CommRing R] [Monoid T]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- The **$\chi$-eigenspace** $M^{T = \chi} = \{m \in M \mid \forall t \in T,\; \tau(t)m =
\chi(t)m\}$ of an $R$-linear representation $\tau$ of a monoid $T$ with respect to a character
$\chi : T \to R^\times$. -/
def charEigenspace (τ : Representation R T M) (χ : T →* Rˣ) : Submodule R M where
  carrier := {m : M | ∀ t : T, τ t m = (χ t : R) • m}
  zero_mem' t := by rw [map_zero, smul_zero]
  add_mem' {x y} hx hy t := by rw [map_add, hx t, hy t, smul_add]
  smul_mem' c {x} hx t := by rw [map_smul, hx t, smul_comm]

lemma charEigenspace_def (τ : Representation R T M) (χ : T →* Rˣ) :
    (charEigenspace τ χ : Set M) = {m : M | ∀ t : T, τ t m = (χ t : R) • m} := by
  rfl

@[simp, grind =]
lemma mem_charEigenspace_iff {τ : Representation R T M} {χ : T →* Rˣ} {m : M} :
    m ∈ charEigenspace τ χ ↔ ∀ t : T, τ t m = (χ t : R) • m := by
  rfl

/-- For a group `G`, the trivial-character eigenspace $M^{G = 1}$ coincides with the submodule of
$G$-invariants `τ.invariants`. -/
@[simp, grind =]
theorem charEigenspace_one_eq_invariants {G : Type*} [Group G] (τ : Representation R G M) :
    charEigenspace τ (1 : G →* Rˣ) = τ.invariants := by
  ext m
  simp

/-- Canonical $R$-linear isomorphism $M^{T = \chi} \xrightarrow{\sim} \mathrm{Hom}_{R[T]}(\chi, M)$
sending $m \in M^{T = \chi}$ to the $T$-intertwining map $r \mapsto r \cdot m$, with inverse
$\varphi \mapsto \varphi(1)$. -/
def charEigenspaceEquivIntertwiningMap (τ : Representation R T M) (χ : T →* Rˣ) :
    charEigenspace τ χ ≃ₗ[R] (ofLinearCharacter χ).IntertwiningMap τ where
  toFun m :=
    { toLinearMap := LinearMap.toSpanSingleton R M m.1
      isIntertwining' t := LinearMap.ext fun r ↦ by
        simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, ofLinearCharacter_apply,
          map_smul, m.2 t, smul_smul, mul_comm] }
  invFun φ := ⟨φ 1, fun t ↦ by
    have hφ := (IntertwiningMap.isIntertwining (ofLinearCharacter χ) τ φ t 1).symm
    rw [ofLinearCharacter_apply, mul_one] at hφ
    exact hφ.trans (by simpa using map_smul φ (χ t : R) (1 : R))⟩
  map_add' m₁ m₂ := by ext; simp
  map_smul' c m := by ext; simp
  left_inv m := Subtype.ext (one_smul R m.1)
  right_inv φ := IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
    simpa [LinearMap.toSpanSingleton_apply] using (map_smul φ r (1 : R)).symm

lemma charEigenspaceEquivIntertwiningMap_def (τ : Representation R T M) (χ : T →* Rˣ)
    (m : charEigenspace τ χ) :
    (charEigenspaceEquivIntertwiningMap τ χ m).toLinearMap =
      LinearMap.toSpanSingleton R M m.1 := by
  rfl

@[simp, grind =]
lemma charEigenspaceEquivIntertwiningMap_apply (τ : Representation R T M) (χ : T →* Rˣ)
    (m : charEigenspace τ χ) (r : R) :
    charEigenspaceEquivIntertwiningMap τ χ m r = r • m.1 := by
  rfl

@[simp, grind =]
lemma coe_charEigenspaceEquivIntertwiningMap_symm_apply (τ : Representation R T M) (χ : T →* Rˣ)
    (φ : (ofLinearCharacter χ).IntertwiningMap τ) :
    ((charEigenspaceEquivIntertwiningMap τ χ).symm φ : M) = φ 1 := by
  rfl

/-- Every $T$-intertwining map $f : M_1 \to M_2$ maps $M_1^{T = \chi}$ into $M_2^{T = \chi}$. -/
lemma IntertwiningMap.apply_mem_charEigenspace {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (f : τ₁.IntertwiningMap τ₂) {χ : T →* Rˣ} {m : M₁}
    (hm : m ∈ charEigenspace τ₁ χ) : f m ∈ charEigenspace τ₂ χ := fun t ↦ by
  rw [← IntertwiningMap.isIntertwining τ₁ τ₂ f t m, mem_charEigenspace_iff.mp hm t, map_smul]

/-- Functorial $R$-linear map $f_\chi : M_1^{T = \chi} \to M_2^{T = \chi}$ induced by a
$T$-intertwining map $f : M_1 \to M_2$. -/
def IntertwiningMap.charEigenspaceMap {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (χ : T →* Rˣ) (f : τ₁.IntertwiningMap τ₂) :
    charEigenspace τ₁ χ →ₗ[R] charEigenspace τ₂ χ :=
  f.toLinearMap.restrict fun _ hm ↦ f.apply_mem_charEigenspace hm

lemma IntertwiningMap.charEigenspaceMap_def {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (χ : T →* Rˣ) (f : τ₁.IntertwiningMap τ₂) :
    f.charEigenspaceMap χ =
      f.toLinearMap.restrict (fun _ hm ↦ f.apply_mem_charEigenspace hm) := by
  rfl

@[simp, grind =]
lemma IntertwiningMap.coe_charEigenspaceMap_apply {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (χ : T →* Rˣ) (f : τ₁.IntertwiningMap τ₂)
    (m : charEigenspace τ₁ χ) :
    (f.charEigenspaceMap χ m : M₂) = f m.1 := by
  rfl

@[simp, grind =]
lemma IntertwiningMap.charEigenspaceMap_id (τ : Representation R T M) (χ : T →* Rˣ) :
    (IntertwiningMap.id τ).charEigenspaceMap χ = LinearMap.id := by
  ext m; rfl

@[simp, grind =]
lemma IntertwiningMap.charEigenspaceMap_comp {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} {τ₃ : Representation R T M₃} (χ : T →* Rˣ)
    (g : τ₂.IntertwiningMap τ₃) (f : τ₁.IntertwiningMap τ₂) :
    (g.comp f).charEigenspaceMap χ = (g.charEigenspaceMap χ).comp (f.charEigenspaceMap χ) := by
  ext m; rfl

/-- The zero $T$-intertwining map induces the zero linear map on $\chi$-eigenspaces. -/
@[simp]
lemma IntertwiningMap.charEigenspaceMap_zero (τ₁ : Representation R T M₁)
    (τ₂ : Representation R T M₂) (χ : T →* Rˣ) :
    (0 : τ₁.IntertwiningMap τ₂).charEigenspaceMap χ = 0 := by
  ext m; rfl

/-- Naturality of `charEigenspaceEquivIntertwiningMap` with respect to $T$-intertwining maps
$f : M_1 \to M_2$: postcomposing with $f$ corresponds to `f.charEigenspaceMap χ`. -/
theorem charEigenspaceEquivIntertwiningMap_naturality {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (χ : T →* Rˣ) (f : τ₁.IntertwiningMap τ₂)
    (m : charEigenspace τ₁ χ) :
    charEigenspaceEquivIntertwiningMap τ₂ χ (f.charEigenspaceMap χ m) =
      f.comp (charEigenspaceEquivIntertwiningMap τ₁ χ m) := by
  ext; simp

/-- Symmetrized naturality of `(charEigenspaceEquivIntertwiningMap _ χ).symm` along a
$T$-intertwining map $f : M_1 \to M_2$. -/
theorem charEigenspaceEquivIntertwiningMap_symm_naturality {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} (χ : T →* Rˣ) (f : τ₁.IntertwiningMap τ₂)
    (φ : (ofLinearCharacter χ).IntertwiningMap τ₁) :
    (charEigenspaceEquivIntertwiningMap τ₂ χ).symm (f.comp φ) =
      f.charEigenspaceMap χ ((charEigenspaceEquivIntertwiningMap τ₁ χ).symm φ) := by
  ext; simp

/-- Left exactness of taking $\chi$-eigenspaces (injectivity part): if $f : M_1 \to M_2$ is an
injective $T$-intertwining map, then $f_\chi : M_1^{T = \chi} \to M_2^{T = \chi}$ is injective. -/
theorem IntertwiningMap.charEigenspaceMap_injective {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} {f : τ₁.IntertwiningMap τ₂} (χ : T →* Rˣ)
    (hf : Function.Injective f) :
    Function.Injective (f.charEigenspaceMap χ) :=
  fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Left exactness of taking $\chi$-eigenspaces (middle exactness part): if
$0 \to M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3$ is exact ($f$ injective and
$\ker g = \mathrm{im}\,f$), then $\ker(g_\chi) = \mathrm{im}(f_\chi)$. -/
theorem IntertwiningMap.ker_charEigenspaceMap_eq_range {τ₁ : Representation R T M₁}
    {τ₂ : Representation R T M₂} {τ₃ : Representation R T M₃}
    {f : τ₁.IntertwiningMap τ₂} {g : τ₂.IntertwiningMap τ₃} (χ : T →* Rˣ)
    (hf : Function.Injective f)
    (hexact : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap) :
    LinearMap.ker (g.charEigenspaceMap χ) = LinearMap.range (f.charEigenspaceMap χ) := by
  apply le_antisymm
  · intro m₂ hm₂
    have hg0 : m₂.1 ∈ LinearMap.ker g.toLinearMap :=
      LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hm₂))
    rw [hexact] at hg0
    obtain ⟨m₁, hm₁⟩ := hg0
    have hm₁' : f m₁ = m₂.1 := hm₁
    have hm₁_mem : m₁ ∈ charEigenspace τ₁ χ := fun t ↦ hf <| by
      calc
        f (τ₁ t m₁) = τ₂ t (f m₁) := IntertwiningMap.isIntertwining τ₁ τ₂ f t m₁
        _ = τ₂ t m₂.1 := by rw [hm₁']
        _ = (χ t : R) • m₂.1 := mem_charEigenspace_iff.mp m₂.2 t
        _ = (χ t : R) • f m₁ := by rw [← hm₁']
        _ = f ((χ t : R) • m₁) := (map_smul f (χ t : R) m₁).symm
    exact ⟨⟨m₁, hm₁_mem⟩, Subtype.ext hm₁'⟩
  · rintro _ ⟨m₁, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hmem : f m₁.1 ∈ LinearMap.range f.toLinearMap := ⟨m₁.1, rfl⟩
    rw [← hexact] at hmem
    exact LinearMap.mem_ker.mp hmem

end CharacterEigenspace

/-! ### Upper-unipotent invariants and induced split-torus representations -/

section UpperUnipotentInvariants

variable {K E V V₁ V₂ V₃ : Type*} [CommRing K] [CommRing E]
  [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂] [AddCommGroup V₃] [Module E V₃]

/-- Conjugating the upper-unipotent matrix `upperRightHom x` by the diagonal torus matrix
`torusHom t` yields `upperRightHom (t.1⁻¹ * x * t.2)`. -/
private lemma conj_torusHom_upperRightHom (t : Kˣ × Kˣ) (x : K) :
    ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))⁻¹ *
      Matrix.GeneralLinearGroup.upperRightHom x *
      (TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t) =
      Matrix.GeneralLinearGroup.upperRightHom (((t.1⁻¹ : Kˣ) : K) * x * (t.2 : K)) := by
  have hinv : ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))⁻¹ =
      (TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t⁻¹) := by
    rw [← map_inv, ← map_inv]
  rw [hinv]
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [Subgroup.coe_subtype, Units.val_mul, TauCeti.GL2Borel.coe_torusHom,
    TauCeti.GL2Borel.coe_mk, Matrix.GeneralLinearGroup.upperRightHom, AddChar.coe_mk,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_assoc]

/-- The diagonal split torus `torusHom t` normalizes `upperUnipotentSubgroup K` inside
$\mathrm{GL}_2(K)$. -/
private lemma conj_torusHom_mem_upperUnipotentSubgroup (t : Kˣ × Kˣ) {n : GL (Fin 2) K}
    (hn : n ∈ Matrix.GeneralLinearGroup.upperUnipotentSubgroup K) :
    ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))⁻¹ * n *
      (TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t) ∈
      Matrix.GeneralLinearGroup.upperUnipotentSubgroup K := by
  obtain ⟨x, rfl⟩ := Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mp hn
  rw [conj_torusHom_upperRightHom]
  exact Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mpr ⟨_, rfl⟩

/-- The $E$-submodule $V^{N(K)}$ of **upper-unipotent invariants** of an $E$-linear representation
$\rho$ of $\mathrm{GL}_2(K)$. -/
noncomputable def upperUnipotentInvariants (ρ : Representation E (GL (Fin 2) K) V) :
    Submodule E V :=
  invariants (ρ.comp (Matrix.GeneralLinearGroup.upperUnipotentSubgroup K).subtype)

lemma upperUnipotentInvariants_def (ρ : Representation E (GL (Fin 2) K) V) :
    upperUnipotentInvariants ρ =
      invariants (ρ.comp (Matrix.GeneralLinearGroup.upperUnipotentSubgroup K).subtype) := by
  rfl

@[simp, grind =]
lemma mem_upperUnipotentInvariants_iff {ρ : Representation E (GL (Fin 2) K) V} {v : V} :
    v ∈ upperUnipotentInvariants ρ ↔
      ∀ n ∈ Matrix.GeneralLinearGroup.upperUnipotentSubgroup K, ρ n v = v := by
  rw [upperUnipotentInvariants_def, mem_invariants]
  exact ⟨fun h n hn ↦ h ⟨n, hn⟩, fun h ⟨n, hn⟩ ↦ h n hn⟩

/-- Characterization of `upperUnipotentInvariants ρ` on additive generators `upperRightHom x`. -/
theorem mem_upperUnipotentInvariants_iff_forall_upperRightHom
    {ρ : Representation E (GL (Fin 2) K) V} {v : V} :
    v ∈ upperUnipotentInvariants ρ ↔
      ∀ x : K, ρ (Matrix.GeneralLinearGroup.upperRightHom x) v = v := by
  rw [mem_upperUnipotentInvariants_iff]
  refine ⟨fun hv x ↦ hv _ (Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mpr ⟨x, rfl⟩),
    fun hv n hn ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mp hn
  exact hv x

/-- Identification of `upperUnipotentInvariants ρ` with the trivial-character eigenspace of the
restricted $N(K)$-representation. -/
theorem upperUnipotentInvariants_eq_charEigenspace (ρ : Representation E (GL (Fin 2) K) V) :
    upperUnipotentInvariants ρ =
      charEigenspace (ρ.comp (Matrix.GeneralLinearGroup.upperUnipotentSubgroup K).subtype) 1 := by
  rw [upperUnipotentInvariants_def, charEigenspace_one_eq_invariants]

/-- Stability of $V^{N(K)}$ under the diagonal split torus $\mathrm{diag}(T(K))$: for every
$t \in K^\times \times K^\times$ and $v \in V^{N(K)}$, $\rho(\mathrm{diag}(t_1, t_2))v \in
V^{N(K)}$. -/
theorem apply_torusHom_mem_upperUnipotentInvariants (ρ : Representation E (GL (Fin 2) K) V)
    (t : Kˣ × Kˣ) {v : V} (hv : v ∈ upperUnipotentInvariants ρ) :
    ρ ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t)) v ∈
      upperUnipotentInvariants ρ := by
  rw [mem_upperUnipotentInvariants_iff] at hv ⊢
  intro n hn
  set g := (TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t)
  have hconj : g⁻¹ * n * g ∈ Matrix.GeneralLinearGroup.upperUnipotentSubgroup K :=
    conj_torusHom_mem_upperUnipotentSubgroup t hn
  calc
    ρ n (ρ g v) = ρ (n * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ (g * (g⁻¹ * n * g)) v := by group
    _ = ρ g (ρ (g⁻¹ * n * g) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ g v := by rw [hv _ hconj]

/-- The induced $E$-linear representation of $T(K) \cong K^\times \times K^\times$ on
$V^{N(K)}$ given by $(t_1, t_2) \cdot v = \rho(\mathrm{diag}(t_1, t_2))v$. -/
noncomputable def upperUnipotentInvariantsTorusRep (ρ : Representation E (GL (Fin 2) K) V) :
    Representation E (Kˣ × Kˣ) (upperUnipotentInvariants ρ) :=
  subrepresentation
    (ρ.comp ((TauCeti.GL2Borel K).subtype.comp TauCeti.GL2Borel.torusHom))
    (upperUnipotentInvariants ρ) fun t _ hv ↦ apply_torusHom_mem_upperUnipotentInvariants ρ t hv

lemma upperUnipotentInvariantsTorusRep_def (ρ : Representation E (GL (Fin 2) K) V) :
    upperUnipotentInvariantsTorusRep ρ =
      subrepresentation
        (ρ.comp ((TauCeti.GL2Borel K).subtype.comp TauCeti.GL2Borel.torusHom))
        (upperUnipotentInvariants ρ)
        (fun t _ hv ↦ apply_torusHom_mem_upperUnipotentInvariants ρ t hv) := by
  rfl

@[simp, grind =]
lemma coe_upperUnipotentInvariantsTorusRep_apply (ρ : Representation E (GL (Fin 2) K) V)
    (t : Kˣ × Kˣ) (v : upperUnipotentInvariants ρ) :
    (upperUnipotentInvariantsTorusRep ρ t v : V) =
      ρ ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t)) v.1 := by
  rfl

/-- Every $\mathrm{GL}_2(K)$-intertwining map sends $V_1^{N(K)}$ into $V_2^{N(K)}$. -/
lemma IntertwiningMap.apply_mem_upperUnipotentInvariants
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    (f : ρ₁.IntertwiningMap ρ₂) {v : V₁} (hv : v ∈ upperUnipotentInvariants ρ₁) :
    f v ∈ upperUnipotentInvariants ρ₂ := by
  rw [mem_upperUnipotentInvariants_iff] at hv ⊢
  intro n hn
  rw [← IntertwiningMap.isIntertwining ρ₁ ρ₂ f n v, hv n hn]

/-- Functorial $T(K)$-intertwining map $V_1^{N(K)} \to V_2^{N(K)}$ induced by a
$\mathrm{GL}_2(K)$-intertwining map $f : V_1 \to V_2$. -/
noncomputable def IntertwiningMap.upperUnipotentInvariantsMap
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    (f : ρ₁.IntertwiningMap ρ₂) :
    (upperUnipotentInvariantsTorusRep ρ₁).IntertwiningMap
      (upperUnipotentInvariantsTorusRep ρ₂) where
  toLinearMap := f.toLinearMap.restrict fun _ hv ↦ f.apply_mem_upperUnipotentInvariants hv
  isIntertwining' t := LinearMap.ext fun v ↦ Subtype.ext <| by
    exact IntertwiningMap.isIntertwining ρ₁ ρ₂ f
      ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t)) v.1

lemma IntertwiningMap.upperUnipotentInvariantsMap_def
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    (f : ρ₁.IntertwiningMap ρ₂) :
    f.upperUnipotentInvariantsMap.toLinearMap =
      f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_upperUnipotentInvariants hv) := by
  rfl

@[simp, grind =]
lemma IntertwiningMap.coe_upperUnipotentInvariantsMap_apply
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    (f : ρ₁.IntertwiningMap ρ₂) (v : upperUnipotentInvariants ρ₁) :
    (f.upperUnipotentInvariantsMap v : V₂) = f v.1 := by
  rfl

@[simp, grind =]
lemma IntertwiningMap.upperUnipotentInvariantsMap_id
    (ρ : Representation E (GL (Fin 2) K) V) :
    (IntertwiningMap.id ρ).upperUnipotentInvariantsMap =
      IntertwiningMap.id (upperUnipotentInvariantsTorusRep ρ) := by
  ext v; rfl

@[simp, grind =]
lemma IntertwiningMap.upperUnipotentInvariantsMap_comp
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    {ρ₃ : Representation E (GL (Fin 2) K) V₃}
    (g : ρ₂.IntertwiningMap ρ₃) (f : ρ₁.IntertwiningMap ρ₂) :
    (g.comp f).upperUnipotentInvariantsMap =
      g.upperUnipotentInvariantsMap.comp f.upperUnipotentInvariantsMap := by
  ext v; rfl

/-- The zero $\mathrm{GL}_2(K)$-intertwining map induces the zero $T(K)$-intertwining map
on upper-unipotent invariants. -/
@[simp]
lemma IntertwiningMap.upperUnipotentInvariantsMap_zero
    (ρ₁ : Representation E (GL (Fin 2) K) V₁) (ρ₂ : Representation E (GL (Fin 2) K) V₂) :
    (0 : ρ₁.IntertwiningMap ρ₂).upperUnipotentInvariantsMap = 0 := by
  ext v; rfl

/-- Left exactness of $V \mapsto V^{N(K)}$ (injectivity part): if $f : V_1 \to V_2$ is an
injective $\mathrm{GL}_2(K)$-intertwining map, then $f|_{V_1^{N(K)}} : V_1^{N(K)} \to V_2^{N(K)}$
is injective. -/
theorem IntertwiningMap.upperUnipotentInvariantsMap_injective
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    {f : ρ₁.IntertwiningMap ρ₂} (hf : Function.Injective f) :
    Function.Injective f.upperUnipotentInvariantsMap :=
  fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Left exactness of $V \mapsto V^{N(K)}$ (middle exactness part): if
$0 \to V_1 \xrightarrow{f} V_2 \xrightarrow{g} V_3$ is an exact sequence of
$\mathrm{GL}_2(K)$-intertwining maps with $f$ injective, then
$\ker\bigl(g|_{V_2^{N(K)}}\bigr) = \mathrm{im}\bigl(f|_{V_1^{N(K)}}\bigr)$. -/
theorem IntertwiningMap.ker_upperUnipotentInvariantsMap_eq_range
    {ρ₁ : Representation E (GL (Fin 2) K) V₁} {ρ₂ : Representation E (GL (Fin 2) K) V₂}
    {ρ₃ : Representation E (GL (Fin 2) K) V₃}
    {f : ρ₁.IntertwiningMap ρ₂} {g : ρ₂.IntertwiningMap ρ₃}
    (hf : Function.Injective f)
    (hexact : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap) :
    LinearMap.ker g.upperUnipotentInvariantsMap.toLinearMap =
      LinearMap.range f.upperUnipotentInvariantsMap.toLinearMap := by
  let N := Matrix.GeneralLinearGroup.upperUnipotentSubgroup K
  have hf_res : Function.Injective (f.res N.subtype) := by
    rwa [IntertwiningMap.coe_res]
  have hexact_res : LinearMap.ker (g.res N.subtype).toLinearMap =
      LinearMap.range (f.res N.subtype).toLinearMap := by
    rwa [IntertwiningMap.toLinearMap_res, IntertwiningMap.toLinearMap_res]
  have hker_eq := IntertwiningMap.ker_charEigenspaceMap_eq_range
    (f := f.res N.subtype) (g := g.res N.subtype) (1 : N →* Eˣ) hf_res hexact_res
  ext v₂
  constructor
  · intro hv₂
    have hg0 : g v₂.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv₂)
    have hv₂_eig : v₂.1 ∈ charEigenspace (ρ₂.comp N.subtype) 1 := by
      rw [← upperUnipotentInvariants_eq_charEigenspace]; exact v₂.2
    have hv₂' : (⟨v₂.1, hv₂_eig⟩ : charEigenspace (ρ₂.comp N.subtype) 1) ∈
        LinearMap.ker ((g.res N.subtype).charEigenspaceMap 1) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      simpa using hg0
    rw [hker_eq] at hv₂'
    obtain ⟨v₁, hv₁⟩ := hv₂'
    have hv₁_inv : v₁.1 ∈ upperUnipotentInvariants ρ₁ := by
      rw [upperUnipotentInvariants_eq_charEigenspace]; exact v₁.2
    refine ⟨⟨v₁.1, hv₁_inv⟩, Subtype.ext ?_⟩
    simpa using congrArg Subtype.val hv₁
  · rintro ⟨v₁, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hmem : f v₁.1 ∈ LinearMap.range f.toLinearMap := ⟨v₁.1, rfl⟩
    rw [← hexact] at hmem
    exact LinearMap.mem_ker.mp hmem

end UpperUnipotentInvariants

/-! ### Highest-weight monomials and the unipotent highest-weight comparison map -/

section HighestWeightMonomialDefs

variable {ι : Type*} (E : Type*) [CommRing E]

/-- The **highest-weight monomial**
$P_0 = \prod_{\sigma \in S} X_{\sigma, 0}^{(h_{1,\sigma} - h_{2,\sigma})_+} \in \mathrm{alg}(h_S)$
inside the multi-embedding algebraic weight submodule `algWeightSubmodule E (↑S) h`. -/
noncomputable def highestWeightMonomial (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) : algWeightSubmodule E (↑S : Set ι) h :=
  ⟨∏ σ ∈ S, (X (σ, (0 : Fin 2)) : MvPolynomial (ι × Fin 2) E) ^ (h.1 σ - h.2 σ).toNat,
    prod_X_pow_mem_algWeightSubmodule S h 0⟩

@[simp, grind =]
lemma coe_highestWeightMonomial (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    (highestWeightMonomial E S h).1 =
      ∏ σ ∈ S, (X (σ, (0 : Fin 2)) : MvPolynomial (ι × Fin 2) E) ^ (h.1 σ - h.2 σ).toNat := by
  rfl

/-- The **highest-weight pure tensor** $1 \otimes P_0 \in F(\alpha, h_S) = E \otimes_E
\mathrm{alg}(h_S)$. -/
noncomputable def highestWeightTmul (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    E ⊗[E] algWeightSubmodule E (↑S : Set ι) h :=
  (1 : E) ⊗ₜ[E] highestWeightMonomial E S h

lemma highestWeightTmul_def (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    highestWeightTmul E S h = (1 : E) ⊗ₜ[E] highestWeightMonomial E S h := by
  rfl

end HighestWeightMonomialDefs

section HighestWeightComparison

variable {ι K E V W : Type*} [CommRing K] [CommRing E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

/-- Over every nontrivial commutative ring `E`, the monic highest-weight monomial $P_0$ is
nonzero in $\mathrm{alg}(h_S)$. -/
theorem highestWeightMonomial_ne_zero [Nontrivial E] (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    highestWeightMonomial E S h ≠ 0 := by
  intro h0
  have heval : MvPolynomial.eval (fun _ ↦ (1 : E)) (highestWeightMonomial E S h).1 = 0 := by
    rw [congrArg Subtype.val h0, Submodule.coe_zero, map_zero]
  simp only [coe_highestWeightMonomial, map_prod, map_pow, eval_X, one_pow,
    Finset.prod_const_one] at heval
  exact one_ne_zero heval

/-- Under `locallyAlgWeightCharTwistEquiv`, the highest-weight pure tensor $1 \otimes P_0$
maps to the highest-weight monomial $P_0$. -/
@[simp, grind =]
lemma locallyAlgWeightCharTwistEquiv_highestWeightTmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    locallyAlgWeightCharTwistEquiv emb S α h (highestWeightTmul E S h) =
      highestWeightMonomial E S h := by
  rw [highestWeightTmul_def, locallyAlgWeightCharTwistEquiv_tmul, one_smul]

/-- Over every nontrivial commutative ring `E`, the highest-weight vector $1 \otimes P_0$ is
nonzero in $E \otimes_E \mathrm{alg}(h_S)$. -/
theorem highestWeightTmul_ne_zero [Nontrivial E] (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    highestWeightTmul E S h ≠ 0 := by
  intro h0
  have hlid := congrArg (_root_.TensorProduct.lid E (algWeightSubmodule E (↑S : Set ι) h)) h0
  rw [highestWeightTmul_def, _root_.TensorProduct.lid_tmul, one_smul, map_zero] at hlid
  exact highestWeightMonomial_ne_zero S h hlid

private lemma det_upperRightHom_eq_one (u : K) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom u) = 1 := by
  have hd := TauCeti.GL2Borel.det_diag (TauCeti.GL2Borel.unipotentHom u)
  rwa [TauCeti.GL2Borel.coe_unipotentHom, TauCeti.GL2Borel.diag_unipotentHom, Prod.fst_one,
    Prod.snd_one, mul_one] at hd

private lemma gl2MvPolyAlgHom_upperRightHom_highestWeightMonomial (emb : ι → (K →+* E))
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (u : K) :
    gl2MvPolyAlgHom emb (Matrix.GeneralLinearGroup.upperRightHom u)
      (highestWeightMonomial E S h).1 = (highestWeightMonomial E S h).1 := by
  simp only [coe_highestWeightMonomial, map_prod, map_pow, gl2MvPolyAlgHom_X, Fin.sum_univ_two]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The highest-weight monomial $P_0 \in \mathrm{alg}(h_S)$ is fixed by every upper-unipotent
element of $N(K)$. -/
theorem highestWeightMonomial_mem_upperUnipotentInvariants (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    highestWeightMonomial E S h ∈ upperUnipotentInvariants (algWeightRep emb S h) := by
  rw [mem_upperUnipotentInvariants_iff_forall_upperRightHom]
  intro u
  apply Subtype.ext
  rw [algWeightRep_apply_coe, algDetChar_apply, det_upperRightHom_eq_one,
    gl2MvPolyAlgHom_upperRightHom_highestWeightMonomial]
  simp

/-- The highest-weight vector $1 \otimes P_0 \in F(\alpha, h_S)$ lies in the upper-unipotent
invariants $F(\alpha, h_S)^{N(K)}$. -/
theorem highestWeightTmul_mem_upperUnipotentInvariants (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    highestWeightTmul E S h ∈ upperUnipotentInvariants (locallyAlgWeightRep emb S α h) := by
  rw [mem_upperUnipotentInvariants_iff_forall_upperRightHom]
  intro u
  have hP0 :=
    (mem_upperUnipotentInvariants_iff_forall_upperRightHom.mp
      (highestWeightMonomial_mem_upperUnipotentInvariants emb S h)) u
  rw [highestWeightTmul_def, locallyAlgWeightRep_tmul, det_upperRightHom_eq_one, map_one,
    Units.val_one, one_mul, hP0]

private lemma gl2MvPolyAlgHom_torusHom_highestWeightMonomial (emb : ι → (K →+* E))
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (t : Kˣ × Kˣ) :
    gl2MvPolyAlgHom emb ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))
      (highestWeightMonomial E S h).1 =
      (∏ σ ∈ S, emb σ (t.1 : K) ^ (h.1 σ - h.2 σ).toNat) • (highestWeightMonomial E S h).1 := by
  simp only [coe_highestWeightMonomial, map_prod, map_pow, gl2MvPolyAlgHom_X, Fin.sum_univ_two,
    Subgroup.coe_subtype, TauCeti.GL2Borel.coe_torusHom, TauCeti.GL2Borel.coe_mk, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_smul, add_zero,
    smul_pow, Finset.prod_smul]

/-- When $h$ is dominant on $S$, the diagonal torus $\mathrm{diag}(t_1, t_2)$ acts on $P_0 \in
\mathrm{alg}(h_S)$ by the lower algebraic torus character
$\chi^{\overline{B}}_{1, h_S}(t_1, t_2)$. -/
theorem algWeightRep_torusHom_highestWeightMonomial (emb : ι → (K →+* E)) (S : Finset ι)
    {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h) (t : Kˣ × Kˣ) :
    algWeightRep emb S h ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))
      (highestWeightMonomial E S h) =
      (lowerAlgTorusChar emb S h t : E) • highestWeightMonomial E S h := by
  apply Subtype.ext
  rw [algWeightRep_apply_coe, SetLike.val_smul, gl2MvPolyAlgHom_torusHom_highestWeightMonomial,
    smul_smul]
  congr 1
  rw [algDetChar_apply, Subgroup.coe_subtype, TauCeti.GL2Borel.det_diag,
    TauCeti.GL2Borel.diag_torusHom, lowerAlgTorusChar_apply, Units.coe_prod,
    Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  have hle : 0 ≤ h.1 σ - h.2 σ := sub_nonneg.mpr ((isDominantWeightOn_iff _ _).mp hdom σ hσ)
  have hadd : h.2 σ + (h.1 σ - h.2 σ).toNat = h.1 σ := by omega
  have hpow : emb σ (t.1 : K) ^ (h.1 σ - h.2 σ).toNat =
      ((Units.map (emb σ).toMonoidHom t.1 ^ ((h.1 σ - h.2 σ).toNat : ℤ) : Eˣ) : E) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rw [map_mul, mul_zpow, Units.val_mul, Units.val_mul, hpow, mul_right_comm, ← Units.val_mul,
    ← zpow_add, hadd]

/-- When $h$ is dominant on $S$, the diagonal torus $\mathrm{diag}(t_1, t_2)$ acts on
$1 \otimes P_0 \in F(\alpha, h_S)$ by $\chi^{\overline{B}}_{\alpha, h_S}(t_1, t_2)$. -/
theorem locallyAlgWeightRep_torusHom_highestWeightTmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (t : Kˣ × Kˣ) :
    locallyAlgWeightRep emb S α h ((TauCeti.GL2Borel K).subtype (TauCeti.GL2Borel.torusHom t))
      (highestWeightTmul E S h) =
      (twistedLowerAlgTorusChar emb S α h t : E) • highestWeightTmul E S h := by
  rw [highestWeightTmul_def, locallyAlgWeightRep_tmul,
    algWeightRep_torusHom_highestWeightMonomial emb S hdom t, Subgroup.coe_subtype,
    TauCeti.GL2Borel.det_diag, TauCeti.GL2Borel.diag_torusHom, map_mul, Units.val_mul, mul_one,
    _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul',
    twistedLowerAlgTorusChar_apply, _root_.TensorProduct.smul_tmul', Units.val_mul, Units.val_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- When $h$ is dominant on $S$, the induced $T(K)$-representation on $F(\alpha, h_S)^{N(K)}$ acts
on $\langle 1 \otimes P_0, \dots \rangle$ by the $\alpha$-twisted lower algebraic torus character
$\chi^{\overline{B}}_{\alpha, h_S}$. -/
theorem upperUnipotentInvariantsTorusRep_highestWeightTmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (t : Kˣ × Kˣ) :
    upperUnipotentInvariantsTorusRep (locallyAlgWeightRep emb S α h) t
      ⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩ =
      (twistedLowerAlgTorusChar emb S α h t : E) •
        ⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩ := by
  apply Subtype.ext
  rw [coe_upperUnipotentInvariantsTorusRep_apply, SetLike.val_smul]
  exact locallyAlgWeightRep_torusHom_highestWeightTmul emb S α hdom t

/-- When $h$ is dominant on $S$, $\langle 1 \otimes P_0, \dots \rangle \in F(\alpha, h_S)^{N(K)}$
lies in the $\chi^{\overline{B}}_{\alpha, h_S}$-eigenspace of $F(\alpha, h_S)^{N(K)}$. -/
theorem highestWeightTmul_mem_charEigenspace_upperUnipotentInvariants (emb : ι → (K →+* E))
    (S : Finset ι) (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)}
    (hdom : IsDominantWeightOn (↑S : Set ι) h) :
    (⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩ :
      upperUnipotentInvariants (locallyAlgWeightRep emb S α h)) ∈
      charEigenspace (upperUnipotentInvariantsTorusRep (locallyAlgWeightRep emb S α h))
        (twistedLowerAlgTorusChar emb S α h) :=
  upperUnipotentInvariantsTorusRep_highestWeightTmul emb S α hdom

/-- For any $\mathrm{GL}_2(K)$-intertwining map $\Phi : F(\alpha, h_S) \to \rho$ with $h$ dominant
on $S$, $\Phi(1 \otimes P_0)$ lies in $(\rho^{N(K)})^{T(K) = \chi^{\overline{B}}_{\alpha, h_S}}$. -/
theorem apply_highestWeightTmul_mem_charEigenspace (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    {ρ : Representation E (GL (Fin 2) K) V}
    (Φ : (locallyAlgWeightRep emb S α h).IntertwiningMap ρ) :
    Φ.upperUnipotentInvariantsMap
      ⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩ ∈
      charEigenspace (upperUnipotentInvariantsTorusRep ρ)
        (twistedLowerAlgTorusChar emb S α h) :=
  Φ.upperUnipotentInvariantsMap.apply_mem_charEigenspace
    (highestWeightTmul_mem_charEigenspace_upperUnipotentInvariants emb S α hdom)

/-- The natural $E$-linear **highest-weight comparison map**
$\mathrm{Hom}_{E[\mathrm{GL}_2(K)]}(F(\alpha, h_S), \rho) \to
\mathrm{Hom}_{E[T(K)]}(\chi^{\overline{B}}_{\alpha, h_S}, \rho^{N(K)})$ induced by evaluating at
the highest-weight vector $1 \otimes P_0$ when $h$ is dominant on $S$. -/
noncomputable def highestWeightComparisonMap (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (ρ : Representation E (GL (Fin 2) K) V) :
    ((locallyAlgWeightRep emb S α h).IntertwiningMap ρ) →ₗ[E]
      ((ofLinearCharacter (twistedLowerAlgTorusChar emb S α h)).IntertwiningMap
        (upperUnipotentInvariantsTorusRep ρ)) :=
  { toFun Φ :=
      charEigenspaceEquivIntertwiningMap (upperUnipotentInvariantsTorusRep ρ)
        (twistedLowerAlgTorusChar emb S α h)
        ⟨Φ.upperUnipotentInvariantsMap
          ⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩,
          apply_highestWeightTmul_mem_charEigenspace emb S α hdom Φ⟩
    map_add' Φ₁ Φ₂ := by ext; simp
    map_smul' c Φ := by rw [RingHom.id_apply]; ext; simp }

lemma highestWeightComparisonMap_def (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (ρ : Representation E (GL (Fin 2) K) V)
    (Φ : (locallyAlgWeightRep emb S α h).IntertwiningMap ρ) :
    highestWeightComparisonMap emb S α hdom ρ Φ =
      charEigenspaceEquivIntertwiningMap (upperUnipotentInvariantsTorusRep ρ)
        (twistedLowerAlgTorusChar emb S α h)
        ⟨Φ.upperUnipotentInvariantsMap
          ⟨highestWeightTmul E S h, highestWeightTmul_mem_upperUnipotentInvariants emb S α h⟩,
          apply_highestWeightTmul_mem_charEigenspace emb S α hdom Φ⟩ := by
  rfl

@[simp, grind =]
lemma coe_highestWeightComparisonMap_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (ρ : Representation E (GL (Fin 2) K) V)
    (Φ : (locallyAlgWeightRep emb S α h).IntertwiningMap ρ) (c : E) :
    (highestWeightComparisonMap emb S α hdom ρ Φ c : V) = c • Φ (highestWeightTmul E S h) := by
  rw [highestWeightComparisonMap_def, charEigenspaceEquivIntertwiningMap_apply, SetLike.val_smul,
    IntertwiningMap.coe_upperUnipotentInvariantsMap_apply]

/-- Evaluating `highestWeightComparisonMap` at `1 : E` recovers $\Phi(1 \otimes P_0)$. -/
lemma coe_highestWeightComparisonMap_apply_one (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (ρ : Representation E (GL (Fin 2) K) V)
    (Φ : (locallyAlgWeightRep emb S α h).IntertwiningMap ρ) :
    (highestWeightComparisonMap emb S α hdom ρ Φ 1 : V) = Φ (highestWeightTmul E S h) := by
  simp

/-- Naturality of `highestWeightComparisonMap` in the target $\mathrm{GL}_2(K)$-representation
`ρ`: postcomposing $\Phi : F(\alpha, h_S) \to \rho$ with $f : \rho \to \sigma$ postcomposes its
comparison image with $f|_{V^{N(K)}}$. -/
@[simp, grind =]
theorem highestWeightComparisonMap_comp (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    {ρ : Representation E (GL (Fin 2) K) V} {σ : Representation E (GL (Fin 2) K) W}
    (f : ρ.IntertwiningMap σ) (Φ : (locallyAlgWeightRep emb S α h).IntertwiningMap ρ) :
    highestWeightComparisonMap emb S α hdom σ (f.comp Φ) =
      f.upperUnipotentInvariantsMap.comp (highestWeightComparisonMap emb S α hdom ρ Φ) := by
  ext; simp

/-- Over every nontrivial commutative ring `E`, the highest-weight comparison map on
$\rho = F(\alpha, h_S)$ evaluated at the identity intertwiner $\mathrm{id}_{F(\alpha, h_S)}$ is
nonzero. -/
theorem highestWeightComparisonMap_id_ne_zero [Nontrivial E] (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h) :
    highestWeightComparisonMap emb S α hdom (locallyAlgWeightRep emb S α h)
      (IntertwiningMap.id (locallyAlgWeightRep emb S α h)) ≠ 0 := by
  intro h0
  have heval :
      ((highestWeightComparisonMap emb S α hdom (locallyAlgWeightRep emb S α h)
        (IntertwiningMap.id (locallyAlgWeightRep emb S α h)) 1 :
          upperUnipotentInvariants (locallyAlgWeightRep emb S α h)) :
        E ⊗[E] algWeightSubmodule E (↑S : Set ι) h) = 0 := by
    rw [h0]; rfl
  rw [coe_highestWeightComparisonMap_apply_one, IntertwiningMap.id_apply] at heval
  exact highestWeightTmul_ne_zero S h heval

end HighestWeightComparison

end Representation

end
