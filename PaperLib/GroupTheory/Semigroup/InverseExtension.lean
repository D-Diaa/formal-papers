module

public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

/-!
# Normal Extensions, $\lambda$-Semidirect Products, and Full Restricted Semidirect Products

This module develops foundational inverse-semigroup extension theory following Lawson
(*Inverse Semigroups*, Chapter 5), Billhardt (1992), and Houghton (1976):

1. **Domain/range idempotents and Kernel** (`InverseSemigroup.domIdem`,
   `InverseSemigroup.ranIdem`, `InverseSemigroup.conKernel`,
   `InverseSemigroup.con_eq_of_conKernel_eq_of_idempotents_rel`): domain $\mathbf{d}(s) = s^* s$
   and range $\mathbf{r}(s) = s s^*$, the Kernel $\mathrm{Ker}\,\rho$ of a congruence on an inverse
   semigroup, and the uniqueness theorem that a congruence is uniquely determined by its Kernel
   and its restriction to $E(S)$.
2. **Normal extension triples, solutions, embeddings, and isomorphisms**
   (`InverseSemigroup.IsNormalExtensionSolution`, `InverseSemigroup.IsNormalExtensionEquiv`,
   `InverseSemigroup.IsNormalExtensionEmbedding`, `InverseSemigroup.IsNormalExtensionIso`,
   `InverseSemigroup.IsConNormalExtensionEmbedding`, `InverseSemigroup.IsConNormalExtensionIso`):
   normal extensions of an inverse semigroup $K$ by an inverse semigroup $T$ along a surjective
   homomorphism $\eta : K \to E(T)$, canonical reduction to congruence pairs $(S, \theta)$, and
   their embeddings and isomorphisms.
3. **Actions by endomorphisms and $\lambda$-semidirect products**
   (`InverseSemigroup.EndAction`, `InverseSemigroup.LambdaSemidirect`,
   `InverseSemigroup.LambdaSemidirect.sndHom`,
   `InverseSemigroup.LambdaSemidirect.kernelSubsemigroup`): actions of an inverse semigroup $T$ on
   an inverse semigroup $K$ by endomorphisms, the $\lambda$-semidirect product
   $K *^\lambda T = \{(a, t) \mid a = \mathbf{r}(t) \cdot a\}$ with operation
   $(a, t)(b, u) = ((\mathbf{r}(t u) \cdot a)(t \cdot b), t u)$, its inverse semigroup structure,
   and the Kernel of its second projection $\pi_2$.
4. **Actions satisfying (AFR) and full restricted semidirect products**
   (`InverseSemigroup.IsAFRAction`, `InverseSemigroup.FullRestrictedSemidirect`,
   `InverseSemigroup.IsAFRAction.eps_act_of_domIdem_act`): property (AFR) for a surjective
   homomorphism $\varepsilon : K \to E(T)$, Lawson's Lemma 5.3.8(1), and the full restricted
   semidirect product $K \bowtie T = \{(a, t) \mid \varepsilon(a) = \mathbf{r}(t)\}$ as an
   inverse subsemigroup of $K *^\lambda T$ with operation $(a, t)(b, u) = (a (t \cdot b), t u)$.

## Main declarations

- `InverseSemigroup.domIdem`, `InverseSemigroup.ranIdem`, `InverseSemigroup.conKernel`,
  `InverseSemigroup.homKernel`,
  `InverseSemigroup.con_eq_of_conKernel_eq_of_idempotents_rel`.
- `InverseSemigroup.idempotentSubsemigroup`, `InverseSemigroup.IsNormalExtensionSolution`,
  `InverseSemigroup.IsNormalExtensionEquiv`, `InverseSemigroup.IsNormalExtensionEmbedding`,
  `InverseSemigroup.IsNormalExtensionIso`, `InverseSemigroup.IsConNormalExtensionEmbedding`,
  `InverseSemigroup.IsConNormalExtensionIso`.
- `InverseSemigroup.EndAction`, `InverseSemigroup.LambdaSemidirect`,
  `InverseSemigroup.LambdaSemidirect.instInverseSemigroup`,
  `InverseSemigroup.LambdaSemidirect.sndHom`,
  `InverseSemigroup.LambdaSemidirect.kernelSubsemigroup`.
- `InverseSemigroup.IsAFRAction`, `InverseSemigroup.IsAFRAction.eps_act_of_domIdem_act`,
  `InverseSemigroup.FullRestrictedSemidirect`,
  `InverseSemigroup.FullRestrictedSemidirect.AFRProduct`,
  `InverseSemigroup.FullRestrictedSemidirect.AFRProduct.instInverseSemigroup`,
  `InverseSemigroup.FullRestrictedSemidirect.AFRProduct.sndHom`,
  `InverseSemigroup.FullRestrictedSemidirect.AFRProduct.kernelMulEquiv`.
-/

@[expose] public section

namespace InverseSemigroup

/-! ### 1. Domain/Range Idempotents, Kernel, and Trace of Congruences -/

section DomRanKernelTrace

variable {S : Type*} [InverseSemigroup S]

/-- The domain idempotent $\mathbf{d}(s) = s^* s \in E(S)$ of an element $s$ in an inverse
semigroup $S$. -/
def domIdem (s : S) : S := star s * s

/-- The range idempotent $\mathbf{r}(s) = s s^* \in E(S)$ of an element $s$ in an inverse
semigroup $S$. -/
def ranIdem (s : S) : S := s * star s

lemma domIdem_def (s : S) : domIdem s = star s * s := rfl

lemma ranIdem_def (s : S) : ranIdem s = s * star s := rfl

/-- The domain idempotent $\mathbf{d}(s) = s^* s$ is idempotent. -/
theorem domIdem_mem_idempotents (s : S) : domIdem s ∈ idempotents S :=
  star_mul_self_mem_idempotents s

/-- The range idempotent $\mathbf{r}(s) = s s^*$ is idempotent. -/
theorem ranIdem_mem_idempotents (s : S) : ranIdem s ∈ idempotents S :=
  mul_star_self_mem_idempotents s

@[simp, grind =] theorem star_domIdem (s : S) : star (domIdem s) = domIdem s :=
  star_eq_self_of_mem_idempotents (domIdem_mem_idempotents s)

@[simp, grind =] theorem star_ranIdem (s : S) : star (ranIdem s) = ranIdem s :=
  star_eq_self_of_mem_idempotents (ranIdem_mem_idempotents s)

@[simp, grind =] theorem domIdem_star (s : S) : domIdem (star s) = ranIdem s := by
  simp only [domIdem, ranIdem, star_star]

@[simp, grind =] theorem ranIdem_star (s : S) : ranIdem (star s) = domIdem s := by
  simp only [domIdem, ranIdem, star_star]

@[simp, grind =] theorem mul_domIdem (s : S) : s * domIdem s = s := by
  rw [domIdem, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

@[simp, grind =] theorem ranIdem_mul (s : S) : ranIdem s * s = s :=
  InverseSemigroup.mul_star_mul_self s

@[simp, grind =] theorem domIdem_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) :
    domIdem e = e := by
  rw [domIdem, star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]

@[simp, grind =] theorem ranIdem_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) :
    ranIdem e = e := by
  rw [ranIdem, star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]

theorem map_domIdem {T : Type*} [InverseSemigroup T] (f : S →ₙ* T) (s : S) :
    f (domIdem s) = domIdem (f s) := by
  rw [domIdem, map_mul, map_star, domIdem]

theorem map_ranIdem {T : Type*} [InverseSemigroup T] (f : S →ₙ* T) (s : S) :
    f (ranIdem s) = ranIdem (f s) := by
  rw [ranIdem, map_mul, map_star, ranIdem]

/-- Product formula $\mathbf{r}(s t) = s \mathbf{r}(t) s^*$ in an inverse semigroup. -/
theorem ranIdem_mul_eq (s t : S) : ranIdem (s * t) = s * ranIdem t * star s := by
  simp only [ranIdem, star_mul, mul_assoc]

/-- Product formula $\mathbf{d}(s t) = t^* \mathbf{d}(s) t$ in an inverse semigroup. -/
theorem domIdem_mul_eq (s t : S) : domIdem (s * t) = star t * domIdem s * t := by
  simp only [domIdem, star_mul, mul_assoc]

/-- $\mathbf{r}(s t) \le \mathbf{r}(s)$ in the natural partial order. -/
theorem ranIdem_mul_naturalLE_left (s t : S) : NaturalLE (ranIdem (s * t)) (ranIdem s) := by
  refine (exists_idempotent_mul_iff _ _).mp
    ⟨ranIdem (s * t), ranIdem_mem_idempotents (s * t), ?_⟩
  rw [ranIdem_mul_eq, ranIdem]
  calc s * ranIdem t * star s
      = s * ranIdem t * (star s * s * star s) := by rw [star_mul_self_mul_star]
    _ = (s * ranIdem t * star s) * (s * star s) := by simp only [mul_assoc]

/-- $\mathbf{d}(s t) \le \mathbf{d}(t)$ in the natural partial order. -/
theorem domIdem_mul_naturalLE_right (s t : S) : NaturalLE (domIdem (s * t)) (domIdem t) := by
  have h := ranIdem_mul_naturalLE_left (star t) (star s)
  simpa only [← star_mul, ranIdem_star] using h

/-- Identity $\mathbf{r}(t u) t = t \mathbf{r}(u)$ in an inverse semigroup. -/
theorem ranIdem_mul_left (t u : S) : ranIdem (t * u) * t = t * ranIdem u := by
  rw [ranIdem_mul_eq]
  calc t * ranIdem u * star t * t
      = t * (ranIdem u * (star t * t)) := by simp only [mul_assoc]
    _ = t * ((star t * t) * ranIdem u) := by
        rw [InverseSemigroup.comm_of_idempotent (ranIdem_mem_idempotents u)
          (star_mul_self_mem_idempotents t)]
    _ = (t * star t * t) * ranIdem u := by simp only [mul_assoc]
    _ = t * ranIdem u := by rw [InverseSemigroup.mul_star_mul_self]

/-- For $e \in E(S)$ and $s \in S$, $\mathbf{r}(s e) \cdot s = s e$. -/
theorem ranIdem_mul_idempotent_mul (s : S) {e : S} (he : e ∈ idempotents S) :
    ranIdem (s * e) * s = s * e := by
  rw [ranIdem_mul_left, ranIdem_eq_self_of_mem_idempotents he]

/-- For $e \in E(S)$, $\mathbf{r}(e s) = e \mathbf{r}(s)$. -/
theorem ranIdem_idempotent_mul {e : S} (he : e ∈ idempotents S) (s : S) :
    ranIdem (e * s) = e * ranIdem s := by
  rw [ranIdem, star_mul, star_eq_self_of_mem_idempotents he, ranIdem]
  calc e * s * (star s * e) = e * ((s * star s) * e) := by simp only [mul_assoc]
    _ = e * (e * (s * star s)) := by
      rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents s) he]
    _ = (e * e) * (s * star s) := by simp only [mul_assoc]
    _ = e * (s * star s) := by rw [mem_idempotents_iff.mp he]

/-- For idempotents $e, f \in E(S)$, $e \le f$ in `NaturalLE` iff $e f = e$. -/
theorem naturalLE_iff_mul_eq_left_of_mem_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : NaturalLE e f ↔ e * f = e := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := (exists_mul_idempotent_iff e f).mpr h
    calc (f * g) * f = f * (g * f) := mul_assoc f g f
      _ = f * (f * g) := by rw [InverseSemigroup.comm_of_idempotent hg hf]
      _ = (f * f) * g := (mul_assoc f f g).symm
      _ = f * g := by rw [mem_idempotents_iff.mp hf]
  · intro h
    refine (exists_idempotent_mul_iff e f).mp ⟨e, he, h.symm⟩

/-- For idempotents $e, f \in E(S)$, $e \le f$ in `NaturalLE` iff $f e = e$. -/
theorem naturalLE_iff_mul_eq_right_of_mem_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : NaturalLE e f ↔ f * e = e := by
  rw [naturalLE_iff_mul_eq_left_of_mem_idempotents he hf,
    InverseSemigroup.comm_of_idempotent he hf]

/-- The *Kernel* $\mathrm{Ker}\,\rho = \{s \in S \mid \exists e \in E(S),\; s \mathrel{\rho} e\}$
of a congruence $\rho$ on an inverse semigroup $S$, bundled as an inverse subsemigroup. -/
def conKernel (ρ : Con S) : InverseSubsemigroup S where
  carrier := {s : S | ∃ e ∈ idempotents S, ρ s e}
  mul_mem' := by
    rintro a b ⟨e, he, hae⟩ ⟨f, hf, hbf⟩
    exact ⟨e * f, mul_mem_idempotents he hf, ρ.mul hae hbf⟩
  star_mem' := by
    rintro a ⟨e, he, hae⟩
    exact ⟨e, he, (star_eq_self_of_mem_idempotents he) ▸ star_rel_of_rel ρ hae⟩

lemma conKernel_def (ρ : Con S) :
    (conKernel ρ : Set S) = {s : S | ∃ e ∈ idempotents S, ρ s e} := rfl

@[simp, grind =] theorem mem_conKernel_iff {ρ : Con S} {s : S} :
    s ∈ conKernel ρ ↔ ∃ e ∈ idempotents S, ρ s e := Iff.rfl

/-- An element $s$ belongs to $\mathrm{Ker}\,\rho$ iff its quotient class $[s]_\rho$ is idempotent
in $S/\rho$. -/
theorem mem_conKernel_iff_coe_mem_idempotents {ρ : Con S} {s : S} :
    s ∈ conKernel ρ ↔ (s : ρ.Quotient) ∈ idempotents ρ.Quotient := by
  rw [Con.mem_idempotents_quotient_iff, mem_conKernel_iff]
  refine ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, ((Con.eq (c := ρ)).mpr h).symm⟩,
    fun ⟨e, he, h⟩ ↦ ⟨e, he, (Con.eq (c := ρ)).mp h.symm⟩⟩

/-- Every idempotent belongs to the Kernel of every congruence. -/
theorem idempotents_subset_conKernel (ρ : Con S) : idempotents S ⊆ conKernel ρ :=
  fun e he ↦ ⟨e, he, ρ.refl e⟩

/-- The *Kernel* of a homomorphism $\phi : S \to_{\mathrm{n}*} T$ between inverse semigroups is the
Kernel of its kernel congruence `Con.ker φ`. -/
def homKernel {T : Type*} [InverseSemigroup T] (φ : S →ₙ* T) : InverseSubsemigroup S :=
  conKernel (Con.ker φ)

@[simp, grind =] theorem mem_homKernel_iff {T : Type*} [InverseSemigroup T]
    {φ : S →ₙ* T} {s : S} : s ∈ homKernel φ ↔ φ s ∈ idempotents T := by
  rw [homKernel, mem_conKernel_iff]
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun hs ↦ ?_⟩
  · change φ s = φ e at h
    rw [h, mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he]
  · refine ⟨s * star s, mul_star_self_mem_idempotents s, ?_⟩
    change φ s = φ (s * star s)
    rw [map_mul, map_star, star_eq_self_of_mem_idempotents hs, mem_idempotents_iff.mp hs]

/-- Characterization of $a \mathrel{\rho} b$ from Kernel and trace:
$a \mathrel{\rho} b \iff \mathbf{d}(a) \mathrel{\rho} \mathbf{d}(b) \land a b^* \in
\mathrm{Ker}\,\rho$. -/
theorem rel_iff_domIdem_and_mul_star_mem_conKernel (ρ : Con S) {a b : S} :
    ρ a b ↔ ρ (domIdem a) (domIdem b) ∧ a * star b ∈ conKernel ρ := by
  constructor
  · intro hab
    refine ⟨ρ.mul (star_rel_of_rel ρ hab) hab,
      ⟨b * star b, mul_star_self_mem_idempotents b, ρ.mul hab (ρ.refl (star b))⟩⟩
  · rintro ⟨hd, hab⟩
    apply (Con.eq (c := ρ)).mp
    have hq_d : (star (a : ρ.Quotient)) * (a : ρ.Quotient) =
        (star (b : ρ.Quotient)) * (b : ρ.Quotient) := by
      simpa only [domIdem, Con.coe_star, ← Con.coe_mul] using (Con.eq (c := ρ)).mpr hd
    have hq_ab : (a : ρ.Quotient) * star (b : ρ.Quotient) ∈ idempotents ρ.Quotient := by
      simpa only [Con.coe_star, ← Con.coe_mul] using
        mem_conKernel_iff_coe_mem_idempotents.mp hab
    have hle1 : NaturalLE (a : ρ.Quotient) (b : ρ.Quotient) := by
      refine (exists_idempotent_mul_iff (a : ρ.Quotient) (b : ρ.Quotient)).mp
        ⟨(a : ρ.Quotient) * star (b : ρ.Quotient), hq_ab, ?_⟩
      calc (a : ρ.Quotient)
          = (a : ρ.Quotient) * (star (a : ρ.Quotient) * (a : ρ.Quotient)) := by
            rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
        _ = (a : ρ.Quotient) * (star (b : ρ.Quotient) * (b : ρ.Quotient)) := by rw [hq_d]
        _ = ((a : ρ.Quotient) * star (b : ρ.Quotient)) * (b : ρ.Quotient) :=
          (mul_assoc _ _ _).symm
    have hq_ba : (b : ρ.Quotient) * star (a : ρ.Quotient) ∈ idempotents ρ.Quotient := by
      have hs := star_eq_self_of_mem_idempotents hq_ab
      rw [star_mul, star_star] at hs
      rwa [← hs] at hq_ab
    have hle2 : NaturalLE (b : ρ.Quotient) (a : ρ.Quotient) := by
      refine (exists_idempotent_mul_iff (b : ρ.Quotient) (a : ρ.Quotient)).mp
        ⟨(b : ρ.Quotient) * star (a : ρ.Quotient), hq_ba, ?_⟩
      calc (b : ρ.Quotient)
          = (b : ρ.Quotient) * (star (b : ρ.Quotient) * (b : ρ.Quotient)) := by
            rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
        _ = (b : ρ.Quotient) * (star (a : ρ.Quotient) * (a : ρ.Quotient)) := by rw [hq_d]
        _ = ((b : ρ.Quotient) * star (a : ρ.Quotient)) * (a : ρ.Quotient) :=
          (mul_assoc _ _ _).symm
    exact NaturalLE.antisymm hle1 hle2

/-- **Kernel–trace uniqueness**: two congruences on an inverse semigroup with the same Kernel and
the same restriction to $E(S)$ coincide. -/
theorem con_eq_of_conKernel_eq_of_idempotents_rel {ρ₁ ρ₂ : Con S}
    (hK : conKernel ρ₁ = conKernel ρ₂)
    (hE : ∀ ⦃e f : S⦄, e ∈ idempotents S → f ∈ idempotents S → (ρ₁ e f ↔ ρ₂ e f)) :
    ρ₁ = ρ₂ := by
  ext a b
  rw [rel_iff_domIdem_and_mul_star_mem_conKernel ρ₁,
    rel_iff_domIdem_and_mul_star_mem_conKernel ρ₂, hK,
    hE (domIdem_mem_idempotents a) (domIdem_mem_idempotents b)]

end DomRanKernelTrace

/-! ### 2. Normal Extension Triples, Solutions, Embeddings, and Isomorphisms -/

section NormalExtensions

/-- The idempotent semilattice $E(T)$ viewed as an inverse subsemigroup of $T$. -/
def idempotentSubsemigroup (T : Type*) [InverseSemigroup T] : InverseSubsemigroup T :=
  InverseSubsemigroup.ofSet (isInverseSubsemigroup_idempotents T)

@[simp, grind =] lemma mem_idempotentSubsemigroup_iff {T : Type*} [InverseSemigroup T] {t : T} :
    t ∈ idempotentSubsemigroup T ↔ t ∈ idempotents T := Iff.rfl

/-- Canonical isomorphism between `idempotentSubsemigroup T` and
`Semigroup.InfSemigroup (Semigroup.IdempotentPoset T)`. -/
def idempotentSubsemigroupEquivInf (T : Type*) [InverseSemigroup T] :
    idempotentSubsemigroup T ≃* Semigroup.InfSemigroup (Semigroup.IdempotentPoset T) where
  toFun e := ⟨⟨e.1, e.2⟩⟩
  invFun e := ⟨e.val.val, e.val.isIdempotent⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The restriction $\eta : \mathrm{Ker}\,\theta \to E(S/\theta)$ of the canonical projection
$\theta^\natural$. -/
def conKernelToIdempotents {S : Type*} [InverseSemigroup S] (θ : Con S) :
    conKernel θ →ₙ* idempotentSubsemigroup θ.Quotient where
  toFun a := ⟨(a.1 : θ.Quotient), mem_conKernel_iff_coe_mem_idempotents.mp a.2⟩
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =] lemma conKernelToIdempotents_apply_val {S : Type*} [InverseSemigroup S]
    (θ : Con S) (a : conKernel θ) :
    ((conKernelToIdempotents θ a : idempotentSubsemigroup θ.Quotient) : θ.Quotient) =
      (a.1 : θ.Quotient) := rfl

/-- `conKernelToIdempotents θ` is surjective onto $E(S/\theta)$. -/
theorem conKernelToIdempotents_surjective {S : Type*} [InverseSemigroup S] (θ : Con S) :
    Function.Surjective (conKernelToIdempotents θ) := by
  rintro ⟨q, hq⟩
  obtain ⟨e, he, rfl⟩ := (Con.mem_idempotents_quotient_iff θ).mp hq
  exact ⟨⟨e, idempotents_subset_conKernel θ he⟩, Subtype.ext rfl⟩

/-- A triple $(\iota, S, \tau)$ is a *solution of the normal extension problem* for a normal
extension triple $(K, \eta, T)$ (where $\eta : K \to E(T)$ is a surjective homomorphism) if
$\iota : K \to_{\mathrm{n}*} S$ is injective, $\tau : S \to_{\mathrm{n}*} T$ is surjective,
$\iota(K) = \mathrm{Ker}\,\tau$, and $\tau \circ \iota = \mathrm{incl}_{E(T)} \circ \eta$. -/
def IsNormalExtensionSolution {K T S : Type*} [InverseSemigroup K] [InverseSemigroup T]
    [InverseSemigroup S] (η : K →ₙ* idempotentSubsemigroup T)
    (ι : K →ₙ* S) (τ : S →ₙ* T) : Prop :=
  Function.Surjective η ∧
    Function.Injective ι ∧
    Function.Surjective τ ∧
    Set.range ι = (homKernel τ : Set S) ∧
    ∀ a : K, τ (ι a) = (η a : T)

lemma isNormalExtensionSolution_def {K T S : Type*} [InverseSemigroup K] [InverseSemigroup T]
    [InverseSemigroup S] (η : K →ₙ* idempotentSubsemigroup T)
    (ι : K →ₙ* S) (τ : S →ₙ* T) :
    IsNormalExtensionSolution η ι τ =
      (Function.Surjective η ∧ Function.Injective ι ∧ Function.Surjective τ ∧
        Set.range ι = (homKernel τ : Set S) ∧ ∀ a : K, τ (ι a) = (η a : T)) := rfl

/-- Two solutions $(\iota, S, \tau)$ and $(\iota', S', \tau')$ for $(K, \eta, T)$ are *equivalent*
if there is an isomorphism $\phi : S \simeq^* S'$ with $\phi \circ \iota = \iota'$ and
$\tau' \circ \phi = \tau$. -/
def IsNormalExtensionEquiv {K T S S' : Type*} [InverseSemigroup K] [InverseSemigroup T]
    [InverseSemigroup S] [InverseSemigroup S']
    (ι : K →ₙ* S) (τ : S →ₙ* T) (ι' : K →ₙ* S') (τ' : S' →ₙ* T) : Prop :=
  ∃ φ : S ≃* S', (∀ a : K, φ (ι a) = ι' a) ∧ (∀ s : S, τ' (φ s) = τ s)

/-- An embedding $\phi : S \to_{\mathrm{n}*} S'$ of a normal extension solution $(\iota, S, \tau)$
into $(\iota', S', \tau')$: $\phi$ is injective, $\phi(\iota(K)) \subseteq \iota'(K')$, and
$\ker \tau = \ker(\tau' \circ \phi)$. -/
def IsNormalExtensionEmbedding {K T S K' T' S' : Type*}
    [InverseSemigroup K] [InverseSemigroup T] [InverseSemigroup S]
    [InverseSemigroup K'] [InverseSemigroup T'] [InverseSemigroup S']
    (ι : K →ₙ* S) (τ : S →ₙ* T) (ι' : K' →ₙ* S') (τ' : S' →ₙ* T')
    (φ : S →ₙ* S') : Prop :=
  Function.Injective φ ∧
    φ '' Set.range ι ⊆ Set.range ι' ∧
    ∀ s₁ s₂ : S, τ s₁ = τ s₂ ↔ τ' (φ s₁) = τ' (φ s₂)

/-- An isomorphism $\phi : S \simeq^* S'$ of normal extension solutions. -/
def IsNormalExtensionIso {K T S K' T' S' : Type*}
    [InverseSemigroup K] [InverseSemigroup T] [InverseSemigroup S]
    [InverseSemigroup K'] [InverseSemigroup T'] [InverseSemigroup S']
    (ι : K →ₙ* S) (τ : S →ₙ* T) (ι' : K' →ₙ* S') (τ' : S' →ₙ* T')
    (φ : S ≃* S') : Prop :=
  φ '' Set.range ι = Set.range ι' ∧
    ∀ s₁ s₂ : S, τ s₁ = τ s₂ ↔ τ' (φ s₁) = τ' (φ s₂)

/-- An embedding $\phi : S \to_{\mathrm{n}*} S'$ of congruence-form normal extensions
$(S, \theta) \hookrightarrow (S', \theta')$: $\phi$ is injective,
$\phi(\mathrm{Ker}\,\theta) \subseteq \mathrm{Ker}\,\theta'$, and
$s_1 \mathrel{\theta} s_2 \iff \phi(s_1) \mathrel{\theta'} \phi(s_2)$. -/
def IsConNormalExtensionEmbedding {S S' : Type*} [InverseSemigroup S] [InverseSemigroup S']
    (θ : Con S) (θ' : Con S') (φ : S →ₙ* S') : Prop :=
  Function.Injective φ ∧
    (∀ a : S, a ∈ conKernel θ → φ a ∈ conKernel θ') ∧
    ∀ s₁ s₂ : S, θ s₁ s₂ ↔ θ' (φ s₁) (φ s₂)

/-- An isomorphism $\phi : S \simeq^* S'$ of congruence-form normal extensions
$(S, \theta) \xrightarrow{\sim} (S', \theta')$. -/
def IsConNormalExtensionIso {S S' : Type*} [InverseSemigroup S] [InverseSemigroup S']
    (θ : Con S) (θ' : Con S') (φ : S ≃* S') : Prop :=
  (∀ a : S, a ∈ conKernel θ ↔ φ a ∈ conKernel θ') ∧
    ∀ s₁ s₂ : S, θ s₁ s₂ ↔ θ' (φ s₁) (φ s₂)

lemma isConNormalExtensionEmbedding_def {S S' : Type*} [InverseSemigroup S] [InverseSemigroup S']
    (θ : Con S) (θ' : Con S') (φ : S →ₙ* S') :
    IsConNormalExtensionEmbedding θ θ' φ =
      (Function.Injective φ ∧ (∀ a : S, a ∈ conKernel θ → φ a ∈ conKernel θ') ∧
        ∀ s₁ s₂ : S, θ s₁ s₂ ↔ θ' (φ s₁) (φ s₂)) := rfl

lemma isConNormalExtensionIso_def {S S' : Type*} [InverseSemigroup S] [InverseSemigroup S']
    (θ : Con S) (θ' : Con S') (φ : S ≃* S') :
    IsConNormalExtensionIso θ θ' φ =
      ((∀ a : S, a ∈ conKernel θ ↔ φ a ∈ conKernel θ') ∧
        ∀ s₁ s₂ : S, θ s₁ s₂ ↔ θ' (φ s₁) (φ s₂)) := rfl

/-- Reflexivity of `IsConNormalExtensionIso`. -/
theorem isConNormalExtensionIso_refl {S : Type*} [InverseSemigroup S] (θ : Con S) :
    IsConNormalExtensionIso θ θ (MulEquiv.refl S) :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of `IsConNormalExtensionIso`. -/
theorem IsConNormalExtensionIso.symm {S S' : Type*} [InverseSemigroup S] [InverseSemigroup S']
    {θ : Con S} {θ' : Con S'} {φ : S ≃* S'} (h : IsConNormalExtensionIso θ θ' φ) :
    IsConNormalExtensionIso θ' θ φ.symm :=
  ⟨fun b ↦ by simpa only [MulEquiv.apply_symm_apply] using (h.1 (φ.symm b)).symm,
   fun s₁ s₂ ↦ by simpa only [MulEquiv.apply_symm_apply] using (h.2 (φ.symm s₁) (φ.symm s₂)).symm⟩

/-- Transitivity of `IsConNormalExtensionIso`. -/
theorem IsConNormalExtensionIso.trans {S₁ S₂ S₃ : Type*}
    [InverseSemigroup S₁] [InverseSemigroup S₂] [InverseSemigroup S₃]
    {θ₁ : Con S₁} {θ₂ : Con S₂} {θ₃ : Con S₃} {φ₁ : S₁ ≃* S₂} {φ₂ : S₂ ≃* S₃}
    (h₁ : IsConNormalExtensionIso θ₁ θ₂ φ₁) (h₂ : IsConNormalExtensionIso θ₂ θ₃ φ₂) :
    IsConNormalExtensionIso θ₁ θ₃ (φ₁.trans φ₂) :=
  ⟨fun a ↦ (h₁.1 a).trans (h₂.1 (φ₁ a)),
   fun s₁ s₂ ↦ (h₁.2 s₁ s₂).trans (h₂.2 (φ₁ s₁) (φ₁ s₂))⟩

/-- Composition of congruence normal-extension embeddings. -/
theorem IsConNormalExtensionEmbedding.comp {S₁ S₂ S₃ : Type*}
    [InverseSemigroup S₁] [InverseSemigroup S₂] [InverseSemigroup S₃]
    {θ₁ : Con S₁} {θ₂ : Con S₂} {θ₃ : Con S₃} {φ₁ : S₁ →ₙ* S₂} {φ₂ : S₂ →ₙ* S₃}
    (h₁ : IsConNormalExtensionEmbedding θ₁ θ₂ φ₁) (h₂ : IsConNormalExtensionEmbedding θ₂ θ₃ φ₂) :
    IsConNormalExtensionEmbedding θ₁ θ₃ (φ₂.comp φ₁) :=
  ⟨h₂.1.comp h₁.1, fun a ha ↦ h₂.2.1 (φ₁ a) (h₁.2.1 a ha),
   fun s₁ s₂ ↦ (h₁.2.2 s₁ s₂).trans (h₂.2.2 (φ₁ s₁) (φ₁ s₂))⟩

/-- Any `IsConNormalExtensionIso` induces an `IsConNormalExtensionEmbedding`. -/
theorem IsConNormalExtensionIso.toEmbedding {S S' : Type*}
    [InverseSemigroup S] [InverseSemigroup S'] {θ : Con S} {θ' : Con S'} {φ : S ≃* S'}
    (h : IsConNormalExtensionIso θ θ' φ) :
    IsConNormalExtensionEmbedding θ θ' φ.toMulHom :=
  ⟨φ.injective, fun a ha ↦ (h.1 a).mp ha, h.2⟩

/-- A bijective `IsConNormalExtensionEmbedding` is an `IsConNormalExtensionIso`. -/
theorem isConNormalExtensionIso_of_embedding_bijective {S S' : Type*}
    [InverseSemigroup S] [InverseSemigroup S'] {θ : Con S} {θ' : Con S'} {φ : S ≃* S'}
    (h : IsConNormalExtensionEmbedding θ θ' φ.toMulHom) :
    IsConNormalExtensionIso θ θ' φ := by
  refine ⟨fun a ↦ ⟨h.2.1 a, fun hφa ↦ ?_⟩, h.2.2⟩
  obtain ⟨e', he', hrel⟩ := mem_conKernel_iff.mp hφa
  have hinv_idem : φ.symm e' ∈ idempotents S := by
    rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he']
  refine mem_conKernel_iff.mpr ⟨φ.symm e', hinv_idem, (h.2.2 a (φ.symm e')).mpr ?_⟩
  simpa only [MulEquiv.toMulHom_eq_coe, MulHom.coe_coe, MulEquiv.apply_symm_apply] using hrel

/-- Any injective homomorphism reflecting congruences is an `IsConNormalExtensionEmbedding`. -/
theorem isConNormalExtensionEmbedding_of_injective_rel_iff {S S' : Type*}
    [InverseSemigroup S] [InverseSemigroup S'] {θ : Con S} {θ' : Con S'} {φ : S →ₙ* S'}
    (hinj : Function.Injective φ) (hrel : ∀ s₁ s₂ : S, θ s₁ s₂ ↔ θ' (φ s₁) (φ s₂)) :
    IsConNormalExtensionEmbedding θ θ' φ := by
  refine ⟨hinj, fun a ha ↦ ?_, hrel⟩
  obtain ⟨e, he, hae⟩ := mem_conKernel_iff.mp ha
  refine mem_conKernel_iff.mpr ⟨φ e, ?_, (hrel a e).mp hae⟩
  rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he]

/-- A solution $(\iota, S, \tau)$ induces an isomorphism $S / \ker\tau \simeq^* T$. -/
noncomputable def quotientKerMulEquiv {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (τ : S →ₙ* T) (hτ : Function.Surjective τ) : (Con.ker τ).Quotient ≃* T :=
  MulEquiv.ofBijective
    ({ toFun := Quotient.lift τ fun _ _ h ↦ h
       map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun s₁ s₂ ↦ map_mul τ s₁ s₂ } :
      (Con.ker τ).Quotient →ₙ* T)
    ⟨fun q₁ q₂ h ↦ Con.induction_on₂ q₁ q₂ (fun _ _ h' ↦ (Con.eq (c := Con.ker τ)).mpr h') h,
     fun t ↦ let ⟨s, hs⟩ := hτ t; ⟨s, hs⟩⟩

end NormalExtensions

/-! ### 3. Actions by Endomorphisms and $\lambda$-Semidirect Products -/

section ActionsAndLambdaSemidirect

/-- An *action of a semigroup $T$ on a semigroup $K$ by endomorphisms*: a map
$T \to \mathrm{End}(K)$ satisfying $(t u) \cdot a = t \cdot (u \cdot a)$ and
$t \cdot (a b) = (t \cdot a)(t \cdot b)$. -/
structure EndAction (T K : Type*) [Semigroup T] [Semigroup K] where
  /-- The action $(t, a) \mapsto t \cdot a$. -/
  act : T → K → K
  /-- Each $t \in T$ acts by a semigroup endomorphism. -/
  act_mul : ∀ (t : T) (a b : K), act t (a * b) = act t a * act t b
  /-- Associativity of the action $(t u) \cdot a = t \cdot (u \cdot a)$. -/
  mul_act : ∀ (t u : T) (a : K), act (t * u) a = act t (act u a)

namespace EndAction

section SemigroupEndAction

variable {T K : Type*} [Semigroup T] [Semigroup K]

/-- The endomorphism $a \mapsto t \cdot a$ associated to $t \in T$. -/
def toMulHom (α : EndAction T K) (t : T) : K →ₙ* K where
  toFun := α.act t
  map_mul' := α.act_mul t

@[simp, grind =] lemma toMulHom_apply (α : EndAction T K) (t : T) (a : K) :
    α.toMulHom t a = α.act t a := rfl

end SemigroupEndAction

section InverseEndAction

variable {T K : Type*} [Semigroup T] [InverseSemigroup K]

/-- When $K$ is an inverse semigroup, every action by endomorphisms preserves `star`. -/
@[simp, grind =] theorem act_star (α : EndAction T K) (t : T) (a : K) :
    α.act t (star a) = star (α.act t a) :=
  InverseSemigroup.map_star (α.toMulHom t) a

/-- When $K$ is an inverse semigroup, every action by endomorphisms preserves idempotents. -/
theorem act_mem_idempotents (α : EndAction T K) (t : T) {e : K} (he : e ∈ idempotents K) :
    α.act t e ∈ idempotents K := by
  rw [mem_idempotents_iff, ← α.act_mul, mem_idempotents_iff.mp he]

/-- When $K$ is an inverse semigroup, every action by endomorphisms preserves `NaturalLE`. -/
theorem act_naturalLE (α : EndAction T K) (t : T) {a b : K} (h : NaturalLE a b) :
    NaturalLE (α.act t a) (α.act t b) := by
  rw [naturalLE_iff] at h ⊢
  rw [← α.act_star, ← α.act_mul, ← α.act_mul, ← h]

end InverseEndAction

end EndAction

/-- The *$\lambda$-semidirect product* $K *^\lambda T = \{(a, t) \in K \times T \mid
a = \mathbf{r}(t) \cdot a\}$ of inverse semigroups $K$ and $T$ with respect to an action $\alpha$
of $T$ on $K$ by endomorphisms. -/
@[ext] structure LambdaSemidirect {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
    (α : EndAction T K) where
  /-- First component $a \in K$. -/
  fst : K
  /-- Second component $t \in T$. -/
  snd : T
  /-- Range-stabilization condition $\mathbf{r}(t) \cdot a = a$. -/
  ran_act : α.act (ranIdem snd) fst = fst

namespace LambdaSemidirect

variable {T K : Type*} [InverseSemigroup T] [InverseSemigroup K] {α : EndAction T K}

private lemma ranIdem_mul_absorb_left (t u v : T) :
    ranIdem (t * (u * v)) * ranIdem (t * u) = ranIdem (t * (u * v)) := by
  rw [← mul_assoc t u v]
  exact (naturalLE_iff_mul_eq_left_of_mem_idempotents
    (ranIdem_mem_idempotents _) (ranIdem_mem_idempotents _)).mp
    (ranIdem_mul_naturalLE_left (t * u) v)

/-- Multiplication on $K *^\lambda T$:
$(a, t)(b, u) = ((\mathbf{r}(t u) \cdot a)(t \cdot b), t u)$. -/
instance instMul : Mul (LambdaSemidirect α) where
  mul x y :=
    { fst := α.act (ranIdem (x.snd * y.snd)) x.fst * α.act x.snd y.fst
      snd := x.snd * y.snd
      ran_act := by
        rw [α.act_mul, ← α.mul_act, mem_idempotents_iff.mp (ranIdem_mem_idempotents _),
          ← α.mul_act, ranIdem_mul_left, α.mul_act, y.ran_act] }

@[simp, grind =] lemma mul_fst (x y : LambdaSemidirect α) :
    (x * y).fst = α.act (ranIdem (x.snd * y.snd)) x.fst * α.act x.snd y.fst := rfl

@[simp, grind =] lemma mul_snd (x y : LambdaSemidirect α) :
    (x * y).snd = x.snd * y.snd := rfl

/-- Semigroup structure on $K *^\lambda T$. -/
instance instSemigroup : Semigroup (LambdaSemidirect α) where
  mul_assoc x y z := by
    apply LambdaSemidirect.ext _ (mul_assoc x.snd y.snd z.snd)
    simp only [mul_fst, mul_snd, α.act_mul, ← α.mul_act, mul_assoc]
    rw [ranIdem_mul_absorb_left x.snd y.snd z.snd, ranIdem_mul_left x.snd (y.snd * z.snd)]

/-- Involution on $K *^\lambda T$: $(a, t)^* = (t^* \cdot a^*, t^*)$. -/
instance instStar : Star (LambdaSemidirect α) where
  star x :=
    { fst := α.act (star x.snd) (star x.fst)
      snd := star x.snd
      ran_act := by
        rw [← α.mul_act, ranIdem_star, domIdem, star_mul_self_mul_star] }

@[simp, grind =] lemma star_fst (x : LambdaSemidirect α) :
    (star x).fst = α.act (star x.snd) (star x.fst) := rfl

@[simp, grind =] lemma star_snd (x : LambdaSemidirect α) :
    (star x).snd = star x.snd := rfl

/-- Involutive star-semigroup structure on $K *^\lambda T$. -/
instance instStarMul : StarMul (LambdaSemidirect α) where
  star_involutive x := by
    apply LambdaSemidirect.ext _ (star_star x.snd)
    simp only [star_fst, star_snd, α.act_star, ← α.mul_act, star_star]
    exact x.ran_act
  star_mul x y := by
    apply LambdaSemidirect.ext _ (star_mul x.snd y.snd)
    simp only [star_fst, star_snd, mul_fst, mul_snd, star_mul, α.act_mul, α.act_star, ← α.mul_act]
    congr 1
    · have h : star y.snd * star x.snd * x.snd =
          ranIdem (star y.snd * star x.snd) * star y.snd := by
        rw [ranIdem_mul_left, ranIdem_star, domIdem, mul_assoc]
      rw [h]
    · have h : star y.snd * star x.snd * ranIdem (x.snd * y.snd) =
          star y.snd * star x.snd := by
        rw [← star_mul, ranIdem, ← mul_assoc, star_mul_self_mul_star, star_mul]
      rw [h]

/-- Characterization of idempotents in $K *^\lambda T$:
$(a, t) \in E(K *^\lambda T) \iff a \in E(K) \land t \in E(T)$. -/
theorem isIdempotentElem_iff {x : LambdaSemidirect α} :
    IsIdempotentElem x ↔ x.fst ∈ idempotents K ∧ x.snd ∈ idempotents T := by
  constructor
  · intro h
    have hsnd : x.snd ∈ idempotents T := congrArg snd h
    have hfst : x.fst * x.fst = x.fst := by
      have h1 := congrArg fst h
      simp only [mul_fst, mem_idempotents_iff.mp hsnd,
        ranIdem_eq_self_of_mem_idempotents hsnd] at h1
      have hr : α.act x.snd x.fst = x.fst := by
        simpa only [ranIdem_eq_self_of_mem_idempotents hsnd] using x.ran_act
      simpa only [hr] using h1
    exact ⟨hfst, hsnd⟩
  · rintro ⟨hf, hs⟩
    apply LambdaSemidirect.ext _ (mem_idempotents_iff.mp hs)
    simp only [mul_fst, mem_idempotents_iff.mp hs, ranIdem_eq_self_of_mem_idempotents hs]
    have hr : α.act x.snd x.fst = x.fst := by
      simpa only [ranIdem_eq_self_of_mem_idempotents hs] using x.ran_act
    rw [hr, mem_idempotents_iff.mp hf]

/-- Inverse semigroup structure on the $\lambda$-semidirect product $K *^\lambda T$. -/
instance instInverseSemigroup : InverseSemigroup (LambdaSemidirect α) where
  mul_star_mul_self x := by
    apply LambdaSemidirect.ext _ (InverseSemigroup.mul_star_mul_self x.snd)
    have h1 : ranIdem (x.snd * star x.snd * x.snd) = ranIdem x.snd := by
      rw [InverseSemigroup.mul_star_mul_self]
    have h2 : ranIdem (x.snd * star x.snd) = ranIdem x.snd :=
      ranIdem_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents x.snd)
    have h3 : x.snd * star x.snd = ranIdem x.snd := rfl
    change α.act (ranIdem (x.snd * star x.snd * x.snd))
        (α.act (ranIdem (x.snd * star x.snd)) x.fst *
          α.act x.snd (α.act (star x.snd) (star x.fst))) *
        α.act (x.snd * star x.snd) x.fst = x.fst
    rw [h1, h2, h3, α.act_mul, ← α.mul_act, ← α.mul_act, ← α.mul_act,
      mem_idempotents_iff.mp (ranIdem_mem_idempotents x.snd),
      show ranIdem x.snd * x.snd * star x.snd = ranIdem x.snd by
        rw [ranIdem_mul, ranIdem],
      x.ran_act, α.act_star, x.ran_act]
    exact InverseSemigroup.mul_star_mul_self x.fst
  comm_of_idempotent {e f} he hf := by
    obtain ⟨hef, hes⟩ := isIdempotentElem_iff.mp he
    obtain ⟨hff, hfs⟩ := isIdempotentElem_iff.mp hf
    have hcomm_s : e.snd * f.snd = f.snd * e.snd :=
      InverseSemigroup.comm_of_idempotent hes hfs
    have hef_idem : e.snd * f.snd ∈ idempotents T := mul_mem_idempotents hes hfs
    apply LambdaSemidirect.ext _ hcomm_s
    simp only [mul_fst, ranIdem_eq_self_of_mem_idempotents hef_idem,
      ranIdem_eq_self_of_mem_idempotents (mul_mem_idempotents hfs hes)]
    have he_act : α.act e.snd e.fst = e.fst := by
      simpa only [ranIdem_eq_self_of_mem_idempotents hes] using e.ran_act
    have hf_act : α.act f.snd f.fst = f.fst := by
      simpa only [ranIdem_eq_self_of_mem_idempotents hfs] using f.ran_act
    have h1 : α.act e.snd f.fst = α.act (e.snd * f.snd) f.fst := by
      rw [α.mul_act, hf_act]
    have h2 : α.act f.snd e.fst = α.act (f.snd * e.snd) e.fst := by
      rw [α.mul_act, he_act]
    rw [h1, h2, hcomm_s]
    exact InverseSemigroup.comm_of_idempotent
      (α.act_mem_idempotents (f.snd * e.snd) hef)
      (α.act_mem_idempotents (f.snd * e.snd) hff)

/-- The second projection $\pi_2 : K *^\lambda T \to_{\mathrm{n}*} T$. -/
def sndHom (α : EndAction T K) : LambdaSemidirect α →ₙ* T where
  toFun := snd
  map_mul' _ _ := rfl

@[simp, grind =] lemma sndHom_apply (x : LambdaSemidirect α) : sndHom α x = x.snd := rfl

/-- The second projection $\pi_2 : K *^\lambda T \to T$ is surjective whenever $K$ is nonempty. -/
theorem sndHom_surjective [Nonempty K] (α : EndAction T K) :
    Function.Surjective (sndHom α) := by
  intro t
  let a₀ : K := Classical.arbitrary K
  refine ⟨⟨α.act (ranIdem t) a₀, t, ?_⟩, rfl⟩
  rw [← α.mul_act, mem_idempotents_iff.mp (ranIdem_mem_idempotents t)]

/-- The congruence $\ker \pi_2$ on $K *^\lambda T$. -/
def sndCon (α : EndAction T K) : Con (LambdaSemidirect α) := Con.ker (sndHom α)

@[simp, grind =] theorem sndCon_iff {x y : LambdaSemidirect α} :
    sndCon α x y ↔ x.snd = y.snd := Iff.rfl

/-- The Kernel $\mathbb{K} = \mathrm{Ker}\,\pi_2 \le K *^\lambda T$. -/
def kernelSubsemigroup (α : EndAction T K) : InverseSubsemigroup (LambdaSemidirect α) :=
  homKernel (sndHom α)

@[simp, grind =] theorem mem_kernelSubsemigroup_iff {x : LambdaSemidirect α} :
    x ∈ kernelSubsemigroup α ↔ x.snd ∈ idempotents T :=
  mem_homKernel_iff

/-- Product of two elements in the Kernel $\mathbb{K} = \mathrm{Ker}\,\pi_2$. -/
lemma kernel_mul_fst {x y : kernelSubsemigroup α} :
    ((x * y : kernelSubsemigroup α) : LambdaSemidirect α).fst =
      α.act (x.1.snd * y.1.snd) x.1.fst * α.act x.1.snd y.1.fst := by
  change α.act (ranIdem (x.1.snd * y.1.snd)) x.1.fst * α.act x.1.snd y.1.fst = _
  rw [ranIdem_eq_self_of_mem_idempotents
    (mul_mem_idempotents (mem_kernelSubsemigroup_iff.mp x.2)
      (mem_kernelSubsemigroup_iff.mp y.2))]

/-- Natural partial order on $K *^\lambda T$:
$(a, t) \le (b, u) \iff t \le u \land a \le \mathbf{r}(t) \cdot b$. -/
theorem naturalLE_iff_components {x y : LambdaSemidirect α} :
    NaturalLE x y ↔ NaturalLE x.snd y.snd ∧ NaturalLE x.fst (α.act (ranIdem x.snd) y.fst) := by
  constructor
  · intro h
    have hs : NaturalLE x.snd y.snd := by
      rw [naturalLE_iff]
      have h' := congrArg snd h
      simpa only [mul_snd, star_snd] using h'
    have hf : NaturalLE x.fst (α.act (ranIdem x.snd) y.fst) := by
      rw [naturalLE_iff]
      have h1 := congrArg fst h
      simp only [mul_fst, mul_snd, star_fst, star_snd, α.act_mul, α.act_star, ← α.mul_act] at h1
      have hysx : y.snd * star x.snd * x.snd = x.snd := hs.symm
      have hysx_r : ranIdem (y.snd * star x.snd * x.snd) = ranIdem x.snd := by rw [hysx]
      have hys : y.snd * star x.snd = ranIdem x.snd := by
        calc y.snd * star x.snd = y.snd * (star x.snd * x.snd * star x.snd) := by
              rw [star_mul_self_mul_star]
          _ = (y.snd * star x.snd * x.snd) * star x.snd := by simp only [mul_assoc]
          _ = x.snd * star x.snd := by rw [hysx]
      have hys_r : ranIdem (y.snd * star x.snd) = ranIdem x.snd := by
        rw [hys, ranIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents x.snd)]
      rw [hysx_r, hys_r, hys, mem_idempotents_iff.mp (ranIdem_mem_idempotents x.snd),
        x.ran_act] at h1
      exact h1
    exact ⟨hs, hf⟩
  · rintro ⟨hs, hf⟩
    rw [naturalLE_iff]
    apply LambdaSemidirect.ext _ (naturalLE_iff.mp hs)
    simp only [mul_fst, mul_snd, star_fst, star_snd, α.act_mul, α.act_star, ← α.mul_act]
    have hysx : y.snd * star x.snd * x.snd = x.snd := hs.symm
    have hys : y.snd * star x.snd = ranIdem x.snd := by
      calc y.snd * star x.snd = y.snd * (star x.snd * x.snd * star x.snd) := by
            rw [star_mul_self_mul_star]
        _ = (y.snd * star x.snd * x.snd) * star x.snd := by simp only [mul_assoc]
        _ = x.snd * star x.snd := by rw [hysx]
    rw [hysx, hys, ranIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents x.snd),
      mem_idempotents_iff.mp (ranIdem_mem_idempotents x.snd), x.ran_act]
    exact naturalLE_iff.mp hf

end LambdaSemidirect

end ActionsAndLambdaSemidirect

/-! ### 4. Actions Satisfying (AFR) and Full Restricted Semidirect Products -/

section FullRestrictedSemidirectSection

/-- Property **(AFR)** for an action $\alpha$ of an inverse semigroup $T$ on an inverse semigroup
$K$ by endomorphisms and a homomorphism $\varepsilon : K \to E(T)$:
$\varepsilon$ is surjective and for all $a \in K$ and $e \in E(T)$,
$e \cdot a = a \iff \varepsilon(a) \le e$. -/
def IsAFRAction {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
    (α : EndAction T K) (ε : K →ₙ* idempotentSubsemigroup T) : Prop :=
  Function.Surjective ε ∧
    ∀ (a : K) (e : idempotentSubsemigroup T), α.act e.1 a = a ↔ NaturalLE (ε a).1 e.1

lemma isAFRAction_def {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
    (α : EndAction T K) (ε : K →ₙ* idempotentSubsemigroup T) :
    IsAFRAction α ε =
      (Function.Surjective ε ∧
        ∀ (a : K) (e : idempotentSubsemigroup T), α.act e.1 a = a ↔ NaturalLE (ε a).1 e.1) := rfl

namespace IsAFRAction

variable {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
variable {α : EndAction T K} {ε : K →ₙ* idempotentSubsemigroup T}

/-- Under (AFR), $\varepsilon(a) \cdot a = a$ for all $a \in K$. -/
theorem eps_act_self (h : IsAFRAction α ε) (a : K) : α.act (ε a).1 a = a :=
  (h.2 a (ε a)).mpr (NaturalLE.refl (ε a).1)

/-- Under (AFR), $\varepsilon(e \cdot a) = e \varepsilon(a)$ for all $e \in E(T)$ and $a \in K$. -/
theorem eps_act_idempotent (h : IsAFRAction α ε) (e : idempotentSubsemigroup T) (a : K) :
    (ε (α.act e.1 a)).1 = e.1 * (ε a).1 := by
  have h1 : ∀ x y : K, (ε (α.act (ε x).1 y)).1 = (ε (x * y)).1 := by
    intro x y
    have hxy : x * y = α.act (ε y).1 x * α.act (ε x).1 y := by
      have h_eps : (ε (x * y)).1 = (ε x).1 * (ε y).1 := congrArg Subtype.val (map_mul ε x y)
      calc x * y = α.act (ε (x * y)).1 (x * y) := (h.eps_act_self (x * y)).symm
        _ = α.act ((ε x).1 * (ε y).1) (x * y) := by rw [h_eps]
        _ = α.act ((ε x).1 * (ε y).1) x * α.act ((ε x).1 * (ε y).1) y := α.act_mul _ x y
        _ = α.act (ε y).1 x * α.act (ε x).1 y := by
            rw [InverseSemigroup.comm_of_idempotent (ε x).2 (ε y).2, α.mul_act (ε y).1 (ε x).1 x,
              h.eps_act_self x,
              InverseSemigroup.comm_of_idempotent (ε y).2 (ε x).2, α.mul_act (ε x).1 (ε y).1 y,
              h.eps_act_self y]
    have hle1 : NaturalLE (ε (x * y)).1 (ε (α.act (ε x).1 y)).1 := by
      have hm : (ε (x * y)).1 = (ε (α.act (ε y).1 x)).1 * (ε (α.act (ε x).1 y)).1 := by
        simpa only [map_mul, InverseSubsemigroup.coe_mul] using
          congrArg (fun z : K ↦ (ε z).1) hxy
      exact (exists_idempotent_mul_iff _ _).mp
        ⟨(ε (α.act (ε y).1 x)).1, (ε _).2, hm⟩
    have hle2 : NaturalLE (ε (α.act (ε x).1 y)).1 (ε (x * y)).1 := by
      refine (h.2 (α.act (ε x).1 y) (ε (x * y))).mp ?_
      have h_eps : (ε (x * y)).1 = (ε x).1 * (ε y).1 := congrArg Subtype.val (map_mul ε x y)
      rw [h_eps, ← α.mul_act, mul_assoc,
        InverseSemigroup.comm_of_idempotent (ε y).2 (ε x).2, ← mul_assoc,
        mem_idempotents_iff.mp (ε x).2, α.mul_act, h.eps_act_self y]
    exact NaturalLE.antisymm hle2 hle1
  obtain ⟨b, hb⟩ := h.1 e
  have hba := h1 b a
  rw [hb] at hba
  have hmul : (ε (b * a)).1 = e.1 * (ε a).1 := by
    rw [map_mul, InverseSubsemigroup.coe_mul, hb]
  exact hba.trans hmul

/-- **Lawson Lemma 5.3.8(1)**: Under (AFR), if $\mathbf{d}(t) \cdot a = a$, then
$\varepsilon(t \cdot a) = \mathbf{r}(t \varepsilon(a))$. -/
theorem eps_act_of_domIdem_act (h : IsAFRAction α ε) {t : T} {a : K}
    (ha : α.act (domIdem t) a = a) :
    (ε (α.act t a)).1 = ranIdem (t * (ε a).1) := by
  have h1 : NaturalLE (ε (α.act t a)).1 (ranIdem (t * (ε a).1)) := by
    refine (h.2 (α.act t a) ⟨ranIdem (t * (ε a).1), ranIdem_mem_idempotents _⟩).mp ?_
    rw [← α.mul_act, ranIdem_mul_idempotent_mul t (ε a).2, α.mul_act, h.eps_act_self a]
  have h2 : NaturalLE (ranIdem (t * (ε a).1)) (ε (α.act t a)).1 := by
    have h_conj : α.act (star t * (ε (α.act t a)).1 * t) a = a := by
      rw [α.mul_act, α.mul_act, h.eps_act_self (α.act t a), ← α.mul_act]
      exact ha
    have h_le_a : NaturalLE (ε a).1 (star t * (ε (α.act t a)).1 * t) :=
      (h.2 a ⟨star t * (ε (α.act t a)).1 * t, conj_mem_idempotents t (ε _).2⟩).mp h_conj
    have h_t : NaturalLE (t * (ε a).1 * star t)
        (t * (star t * (ε (α.act t a)).1 * t) * star t) :=
      (NaturalLE.refl t).mul_mono h_le_a |>.mul_mono (NaturalLE.refl (star t))
    have h_eq1 : ranIdem (t * (ε a).1) = t * (ε a).1 * star t := by
      rw [ranIdem_mul_eq, ranIdem_eq_self_of_mem_idempotents (ε a).2]
    have h_eq2 : t * (star t * (ε (α.act t a)).1 * t) * star t =
        ranIdem t * (ε (α.act t a)).1 := by
      calc t * (star t * (ε (α.act t a)).1 * t) * star t
          = (t * star t) * ((ε (α.act t a)).1 * (t * star t)) := by simp only [mul_assoc]
        _ = (t * star t) * ((t * star t) * (ε (α.act t a)).1) := by
            rw [InverseSemigroup.comm_of_idempotent (ε _).2 (mul_star_self_mem_idempotents t)]
        _ = ((t * star t) * (t * star t)) * (ε (α.act t a)).1 := by simp only [mul_assoc]
        _ = ranIdem t * (ε (α.act t a)).1 := by
            rw [mem_idempotents_iff.mp (mul_star_self_mem_idempotents t)]; rfl
    rw [h_eq1]
    exact h_t.trans (by
      rw [h_eq2]
      exact (exists_idempotent_mul_iff _ _).mp ⟨ranIdem t, ranIdem_mem_idempotents t, rfl⟩)
  exact NaturalLE.antisymm h1 h2

/-- Under (AFR), $\varepsilon(t \cdot a) = \mathbf{r}(t \varepsilon(a))$ for all $t \in T$ and
$a \in K$. -/
theorem eps_act (h : IsAFRAction α ε) (t : T) (a : K) :
    (ε (α.act t a)).1 = ranIdem (t * (ε a).1) := by
  let a' : K := α.act (domIdem t) a
  have ha'1 : α.act t a = α.act t a' := by
    change α.act t a = α.act t (α.act (domIdem t) a)
    rw [← α.mul_act, mul_domIdem]
  have ha'2 : α.act (domIdem t) a' = a' := by
    change α.act (domIdem t) (α.act (domIdem t) a) = α.act (domIdem t) a
    rw [← α.mul_act, mem_idempotents_iff.mp (domIdem_mem_idempotents t)]
  rw [ha'1, h.eps_act_of_domIdem_act ha'2,
    h.eps_act_idempotent ⟨domIdem t, domIdem_mem_idempotents t⟩ a, ← mul_assoc, mul_domIdem]

end IsAFRAction

/-- Helper: $\mathbf{r}(t \mathbf{r}(u)) = \mathbf{r}(t u)$ in any inverse semigroup. -/
theorem ranIdem_mul_ranIdem {T : Type*} [InverseSemigroup T] (t u : T) :
    ranIdem (t * ranIdem u) = ranIdem (t * u) := by
  rw [ranIdem_mul_eq, ranIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents u),
    ← ranIdem_mul_eq]

/-- The *full restricted semidirect product* $K \bowtie T = \{(a, t) \in K \times T \mid
\varepsilon(a) = \mathbf{r}(t)\}$ associated to an action $\alpha$ of $T$ on $K$ satisfying
(AFR) with respect to $\varepsilon : K \to E(T)$. -/
@[ext] structure FullRestrictedSemidirect {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
    (α : EndAction T K) (ε : K →ₙ* idempotentSubsemigroup T) where
  /-- First component $a \in K$. -/
  fst : K
  /-- Second component $t \in T$. -/
  snd : T
  /-- Restriction condition $\varepsilon(a) = \mathbf{r}(t)$. -/
  eps_eq_ran : (ε fst).1 = ranIdem snd

namespace FullRestrictedSemidirect

variable {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
variable {α : EndAction T K} {ε : K →ₙ* idempotentSubsemigroup T}

/-- The canonical injection $K \bowtie T \hookrightarrow K *^\lambda T$ (when (AFR) holds). -/
def toLambda (hAFR : IsAFRAction α ε) (x : FullRestrictedSemidirect α ε) : LambdaSemidirect α where
  fst := x.fst
  snd := x.snd
  ran_act := by rw [← x.eps_eq_ran]; exact hAFR.eps_act_self x.fst

@[simp, grind =] lemma toLambda_fst (hAFR : IsAFRAction α ε) (x : FullRestrictedSemidirect α ε) :
    (toLambda hAFR x).fst = x.fst := rfl

@[simp, grind =] lemma toLambda_snd (hAFR : IsAFRAction α ε) (x : FullRestrictedSemidirect α ε) :
    (toLambda hAFR x).snd = x.snd := rfl

/-- The underlying set of $K \bowtie T$ inside $K *^\lambda T$ is an inverse subsemigroup. -/
def subsemigroupOfLambda (hAFR : IsAFRAction α ε) :
    InverseSubsemigroup (LambdaSemidirect α) where
  carrier := {x : LambdaSemidirect α | (ε x.fst).1 = ranIdem x.snd}
  mul_mem' := by
    rintro x y hx hy
    change (ε (α.act (ranIdem (x.snd * y.snd)) x.fst * α.act x.snd y.fst)).1 =
      ranIdem (x.snd * y.snd)
    have hmul : (ε (α.act (ranIdem (x.snd * y.snd)) x.fst * α.act x.snd y.fst)).1 =
        (ε (α.act (ranIdem (x.snd * y.snd)) x.fst)).1 * (ε (α.act x.snd y.fst)).1 :=
      congrArg Subtype.val (map_mul ε _ _)
    rw [hmul, hAFR.eps_act_idempotent ⟨ranIdem (x.snd * y.snd), ranIdem_mem_idempotents _⟩ x.fst,
      hx, hAFR.eps_act x.snd y.fst, hy, ranIdem_mul_ranIdem]
    have hle : ranIdem (x.snd * y.snd) * ranIdem x.snd = ranIdem (x.snd * y.snd) :=
      (naturalLE_iff_mul_eq_left_of_mem_idempotents (ranIdem_mem_idempotents _)
        (ranIdem_mem_idempotents _)).mp (ranIdem_mul_naturalLE_left x.snd y.snd)
    rw [hle, mem_idempotents_iff.mp (ranIdem_mem_idempotents _)]
  star_mem' := by
    rintro x hx
    change (ε (α.act (star x.snd) (star x.fst))).1 = ranIdem (star x.snd)
    rw [hAFR.eps_act, show (ε (star x.fst)).1 = (ε x.fst).1 by
      have hv := congrArg Subtype.val (InverseSemigroup.map_star ε x.fst)
      simpa only [InverseSubsemigroup.coe_star, star_eq_self_of_mem_idempotents (ε x.fst).2]
        using hv,
      hx, ranIdem_star, ranIdem_mul_eq,
      ranIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents _), star_star, ranIdem,
      ← mul_assoc, star_mul_self_mul_star, domIdem]

/-- On $K \bowtie T$, the $\lambda$-semidirect multiplication simplifies to the ordinary semidirect
formula $(a, t)(b, u) = (a (t \cdot b), t u)$. -/
theorem mul_fst_eq_ordinary (hAFR : IsAFRAction α ε) (x y : FullRestrictedSemidirect α ε) :
    α.act (ranIdem (x.snd * y.snd)) x.fst * α.act x.snd y.fst =
      x.fst * α.act x.snd y.fst := by
  have heps : (ε (x.fst * α.act x.snd y.fst)).1 = ranIdem (x.snd * y.snd) := by
    rw [show (ε (x.fst * α.act x.snd y.fst)).1 = (ε x.fst).1 * (ε (α.act x.snd y.fst)).1 from
      congrArg Subtype.val (map_mul ε _ _), x.eps_eq_ran, hAFR.eps_act, y.eps_eq_ran,
      ranIdem_mul_ranIdem]
    exact (naturalLE_iff_mul_eq_right_of_mem_idempotents (ranIdem_mem_idempotents _)
      (ranIdem_mem_idempotents _)).mp (ranIdem_mul_naturalLE_left x.snd y.snd)
  have h1 : α.act (ranIdem (x.snd * y.snd)) (x.fst * α.act x.snd y.fst) =
      x.fst * α.act x.snd y.fst := by
    rw [← heps]; exact hAFR.eps_act_self _
  rw [← h1, α.act_mul, ← α.mul_act, ranIdem_mul_left, α.mul_act,
    show α.act (ranIdem y.snd) y.fst = y.fst by
      rw [← y.eps_eq_ran]; exact hAFR.eps_act_self y.fst]

/-- Multiplication on $K \bowtie T$ (given `hAFR : IsAFRAction α ε`), using the ordinary
semidirect multiplication rule $(a, t)(b, u) = (a (t \cdot b), t u)$. -/
def mul (hAFR : IsAFRAction α ε) (x y : FullRestrictedSemidirect α ε) :
    FullRestrictedSemidirect α ε where
  fst := x.fst * α.act x.snd y.fst
  snd := x.snd * y.snd
  eps_eq_ran := by
    rw [show (ε (x.fst * α.act x.snd y.fst)).1 = (ε x.fst).1 * (ε (α.act x.snd y.fst)).1 from
      congrArg Subtype.val (map_mul ε _ _), x.eps_eq_ran, hAFR.eps_act, y.eps_eq_ran,
      ranIdem_mul_ranIdem]
    exact (naturalLE_iff_mul_eq_right_of_mem_idempotents (ranIdem_mem_idempotents _)
      (ranIdem_mem_idempotents _)).mp (ranIdem_mul_naturalLE_left x.snd y.snd)

/-- Involution on $K \bowtie T$: $(a, t)^* = (t^* \cdot a^*, t^*)$. -/
def inv (hAFR : IsAFRAction α ε) (x : FullRestrictedSemidirect α ε) :
    FullRestrictedSemidirect α ε where
  fst := α.act (star x.snd) (star x.fst)
  snd := star x.snd
  eps_eq_ran := by
    rw [hAFR.eps_act, show (ε (star x.fst)).1 = (ε x.fst).1 by
      have hv := congrArg Subtype.val (InverseSemigroup.map_star ε x.fst)
      simpa only [InverseSubsemigroup.coe_star, star_eq_self_of_mem_idempotents (ε x.fst).2]
        using hv,
      x.eps_eq_ran, ranIdem_star, ranIdem_mul_eq,
      ranIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents _), star_star, ranIdem,
      ← mul_assoc, star_mul_self_mul_star, domIdem]

end FullRestrictedSemidirect

namespace FullRestrictedSemidirect

/-- Bundled type for the full restricted semidirect product carrying its (AFR) proof, so that
`InverseSemigroup` is a canonical typeclass instance with multiplication
$(a, t)(b, u) = (a (t \cdot b), t u)$. -/
@[ext] structure AFRProduct {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
    (α : EndAction T K) (ε : K →ₙ* idempotentSubsemigroup T) (hAFR : IsAFRAction α ε) where
  /-- First component $a \in K$. -/
  fst : K
  /-- Second component $t \in T$. -/
  snd : T
  /-- Restriction condition $\varepsilon(a) = \mathbf{r}(t)$. -/
  eps_eq_ran : (ε fst).1 = ranIdem snd

namespace AFRProduct

variable {T K : Type*} [InverseSemigroup T] [InverseSemigroup K]
variable {α : EndAction T K} {ε : K →ₙ* idempotentSubsemigroup T} {hAFR : IsAFRAction α ε}

/-- Coercion of an `AFRProduct` element to `FullRestrictedSemidirect`. -/
def toFRS (x : AFRProduct α ε hAFR) : FullRestrictedSemidirect α ε :=
  ⟨x.fst, x.snd, x.eps_eq_ran⟩

/-- Multiplication on $K \bowtie T$: $(a, t)(b, u) = (a (t \cdot b), t u)$. -/
instance instMul : Mul (AFRProduct α ε hAFR) where
  mul x y :=
    let m := FullRestrictedSemidirect.mul hAFR x.toFRS y.toFRS
    ⟨m.fst, m.snd, m.eps_eq_ran⟩

@[simp, grind =] lemma mul_fst (x y : AFRProduct α ε hAFR) :
    (x * y).fst = x.fst * α.act x.snd y.fst := rfl

@[simp, grind =] lemma mul_snd (x y : AFRProduct α ε hAFR) :
    (x * y).snd = x.snd * y.snd := rfl

/-- Involution on $K \bowtie T$: $(a, t)^* = (t^* \cdot a^*, t^*)$. -/
instance instStar : Star (AFRProduct α ε hAFR) where
  star x :=
    let s := FullRestrictedSemidirect.inv hAFR x.toFRS
    ⟨s.fst, s.snd, s.eps_eq_ran⟩

@[simp, grind =] lemma star_fst (x : AFRProduct α ε hAFR) :
    (star x).fst = α.act (star x.snd) (star x.fst) := rfl

@[simp, grind =] lemma star_snd (x : AFRProduct α ε hAFR) :
    (star x).snd = star x.snd := rfl

/-- Canonical embedding $K \bowtie T \hookrightarrow K *^\lambda T$ whose image is
`subsemigroupOfLambda hAFR`. -/
def toSubsemigroupOfLambda (x : AFRProduct α ε hAFR) : subsemigroupOfLambda hAFR :=
  ⟨FullRestrictedSemidirect.toLambda hAFR x.toFRS, x.eps_eq_ran⟩

theorem toSubsemigroupOfLambda_injective :
    Function.Injective (toSubsemigroupOfLambda (hAFR := hAFR)) := by
  rintro ⟨a₁, t₁, h₁⟩ ⟨a₂, t₂, h₂⟩ h
  have hval := congrArg Subtype.val h
  exact AFRProduct.ext (congrArg LambdaSemidirect.fst hval) (congrArg LambdaSemidirect.snd hval)

theorem toSubsemigroupOfLambda_mul (x y : AFRProduct α ε hAFR) :
    toSubsemigroupOfLambda (x * y) = toSubsemigroupOfLambda x * toSubsemigroupOfLambda y := by
  apply Subtype.ext
  exact LambdaSemidirect.ext
    (FullRestrictedSemidirect.mul_fst_eq_ordinary hAFR x.toFRS y.toFRS).symm rfl

theorem toSubsemigroupOfLambda_star (x : AFRProduct α ε hAFR) :
    toSubsemigroupOfLambda (star x) = star (toSubsemigroupOfLambda x) := by
  apply Subtype.ext
  exact LambdaSemidirect.ext rfl rfl

/-- Semigroup structure on $K \bowtie T$. -/
instance instSemigroup : Semigroup (AFRProduct α ε hAFR) where
  mul_assoc x y z := toSubsemigroupOfLambda_injective <| by
    simp only [toSubsemigroupOfLambda_mul, mul_assoc]

/-- Involutive star-semigroup structure on $K \bowtie T$. -/
instance instStarMul : StarMul (AFRProduct α ε hAFR) where
  star_involutive x := toSubsemigroupOfLambda_injective <| by
    simp only [toSubsemigroupOfLambda_star, star_star]
  star_mul x y := toSubsemigroupOfLambda_injective <| by
    simp only [toSubsemigroupOfLambda_star, toSubsemigroupOfLambda_mul, star_mul]

/-- Inverse semigroup structure on the full restricted semidirect product $K \bowtie T$. -/
instance instInverseSemigroup : InverseSemigroup (AFRProduct α ε hAFR) where
  mul_star_mul_self x := toSubsemigroupOfLambda_injective <| by
    simp only [toSubsemigroupOfLambda_mul, toSubsemigroupOfLambda_star,
      InverseSemigroup.mul_star_mul_self]
  comm_of_idempotent {e f} he hf := toSubsemigroupOfLambda_injective <| by
    have he' : toSubsemigroupOfLambda e * toSubsemigroupOfLambda e = toSubsemigroupOfLambda e := by
      rw [← toSubsemigroupOfLambda_mul, he]
    have hf' : toSubsemigroupOfLambda f * toSubsemigroupOfLambda f = toSubsemigroupOfLambda f := by
      rw [← toSubsemigroupOfLambda_mul, hf]
    simpa only [toSubsemigroupOfLambda_mul] using InverseSemigroup.comm_of_idempotent he' hf'

/-- Canonical isomorphism between `AFRProduct α ε hAFR` and the inverse subsemigroup
`subsemigroupOfLambda hAFR` of $K *^\lambda T$. -/
def mulEquivSubsemigroupOfLambda : AFRProduct α ε hAFR ≃* subsemigroupOfLambda hAFR where
  toFun := toSubsemigroupOfLambda
  invFun x := ⟨x.1.fst, x.1.snd, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := toSubsemigroupOfLambda_mul

/-- The second projection $\pi_2 : K \bowtie T \to_{\mathrm{n}*} T$. -/
def sndHom (hAFR : IsAFRAction α ε) : AFRProduct α ε hAFR →ₙ* T where
  toFun := snd
  map_mul' _ _ := rfl

@[simp, grind =] lemma sndHom_apply (x : AFRProduct α ε hAFR) : sndHom hAFR x = x.snd := rfl

/-- The second projection $\pi_2 : K \bowtie T \to T$ is surjective. -/
theorem sndHom_surjective (hAFR : IsAFRAction α ε) : Function.Surjective (sndHom hAFR) := by
  intro t
  obtain ⟨a, ha⟩ := hAFR.1 ⟨ranIdem t, ranIdem_mem_idempotents t⟩
  exact ⟨⟨a, t, congrArg Subtype.val ha⟩, rfl⟩

/-- The congruence $\Theta = \ker \pi_2$ on $K \bowtie T$. -/
def sndCon (hAFR : IsAFRAction α ε) : Con (AFRProduct α ε hAFR) := Con.ker (sndHom hAFR)

@[simp, grind =] theorem sndCon_iff {x y : AFRProduct α ε hAFR} :
    sndCon hAFR x y ↔ x.snd = y.snd := Iff.rfl

/-- The Kernel $\mathbb{K} = \mathrm{Ker}\,\pi_2 \le K \bowtie T$. -/
def kernelSubsemigroup (hAFR : IsAFRAction α ε) : InverseSubsemigroup (AFRProduct α ε hAFR) :=
  homKernel (sndHom hAFR)

@[simp, grind =] theorem mem_kernelSubsemigroup_iff {x : AFRProduct α ε hAFR} :
    x ∈ kernelSubsemigroup hAFR ↔ x.snd ∈ idempotents T :=
  mem_homKernel_iff

/-- Canonical isomorphism $K \simeq^* \mathrm{Ker}\,\pi_2$ sending $a \mapsto (a, \varepsilon(a))$.
-/
def kernelMulEquiv (hAFR : IsAFRAction α ε) : K ≃* kernelSubsemigroup hAFR where
  toFun a :=
    ⟨⟨a, (ε a).1, (ranIdem_eq_self_of_mem_idempotents (ε a).2).symm⟩,
     mem_kernelSubsemigroup_iff.mpr (ε a).2⟩
  invFun x := x.1.fst
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    have he : x.1.snd ∈ idempotents T := mem_kernelSubsemigroup_iff.mp x.2
    exact AFRProduct.ext rfl (x.1.eps_eq_ran.trans (ranIdem_eq_self_of_mem_idempotents he))
  map_mul' a b := by
    apply Subtype.ext
    apply AFRProduct.ext _ (congrArg Subtype.val (map_mul ε a b))
    change a * b = a * α.act (ε a).1 b
    have h2 : (ε (a * b)).1 = (ε a).1 * (ε b).1 := congrArg Subtype.val (map_mul ε a b)
    have hle : NaturalLE (ε (a * b)).1 (ε a).1 := by
      rw [h2]
      exact (exists_mul_idempotent_iff _ _).mp ⟨(ε b).1, (ε b).2, rfl⟩
    have hact : α.act (ε a).1 (a * b) = a * b := (hAFR.2 (a * b) (ε a)).mpr hle
    rw [← hact, α.act_mul, hAFR.eps_act_self a]

@[simp, grind =] lemma kernelMulEquiv_apply_fst (hAFR : IsAFRAction α ε) (a : K) :
    (kernelMulEquiv hAFR a : AFRProduct α ε hAFR).fst = a := rfl

@[simp, grind =] lemma kernelMulEquiv_apply_snd (hAFR : IsAFRAction α ε) (a : K) :
    (kernelMulEquiv hAFR a : AFRProduct α ε hAFR).snd = (ε a).1 := rfl

/-- $K \bowtie T$ is a solution of the normal extension problem for $(K, \varepsilon, T)$. -/
theorem isNormalExtensionSolution (hAFR : IsAFRAction α ε) :
    IsNormalExtensionSolution ε
      ((kernelSubsemigroup hAFR).subtype.comp (kernelMulEquiv hAFR).toMulHom)
      (sndHom hAFR) := by
  refine ⟨hAFR.1,
    (InverseSubsemigroup.subtype_injective _).comp (kernelMulEquiv hAFR).injective,
    sndHom_surjective hAFR, ?_, fun a ↦ rfl⟩
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, kernelSubsemigroup]
  constructor
  · rintro ⟨a, rfl⟩
    exact (kernelMulEquiv hAFR a).2
  · intro hx
    exact ⟨(kernelMulEquiv hAFR).symm ⟨x, hx⟩,
      congrArg Subtype.val ((kernelMulEquiv hAFR).apply_symm_apply ⟨x, hx⟩)⟩

/-- Characterization of idempotents in $K \bowtie T$:
$(a, t) \in E(K \bowtie T) \iff a \in E(K) \land t \in E(T)$. -/
theorem isIdempotentElem_iff {x : AFRProduct α ε hAFR} :
    IsIdempotentElem x ↔ x.fst ∈ idempotents K ∧ x.snd ∈ idempotents T := by
  constructor
  · intro h
    have h' : IsIdempotentElem (toSubsemigroupOfLambda x).1 := by
      have hm := congrArg (fun z ↦ (toSubsemigroupOfLambda z).1) h
      rw [toSubsemigroupOfLambda_mul, InverseSubsemigroup.coe_mul] at hm
      exact hm
    exact LambdaSemidirect.isIdempotentElem_iff.mp h'
  · intro h
    apply toSubsemigroupOfLambda_injective
    rw [toSubsemigroupOfLambda_mul]
    exact Subtype.ext (LambdaSemidirect.isIdempotentElem_iff.mpr h)

/-- Natural partial order on $K \bowtie T$:
$(a, t) \le (b, u) \iff t \le u \land a \le \mathbf{r}(t) \cdot b$. -/
theorem naturalLE_iff_components {x y : AFRProduct α ε hAFR} :
    NaturalLE x y ↔ NaturalLE x.snd y.snd ∧ NaturalLE x.fst (α.act (ranIdem x.snd) y.fst) := by
  have h1 : NaturalLE x y ↔
      NaturalLE (toSubsemigroupOfLambda x).1 (toSubsemigroupOfLambda y).1 := by
    rw [← InverseSubsemigroup.naturalLE_subtype_iff (subsemigroupOfLambda hAFR)]
    constructor
    · intro h
      rw [naturalLE_iff] at h ⊢
      rw [← toSubsemigroupOfLambda_star, ← toSubsemigroupOfLambda_mul,
        ← toSubsemigroupOfLambda_mul, ← h]
    · intro h
      rw [naturalLE_iff] at h ⊢
      apply toSubsemigroupOfLambda_injective
      simpa only [toSubsemigroupOfLambda_mul, toSubsemigroupOfLambda_star] using h
  rw [h1, LambdaSemidirect.naturalLE_iff_components]
  rfl

end AFRProduct

end FullRestrictedSemidirect

end FullRestrictedSemidirectSection

end InverseSemigroup
