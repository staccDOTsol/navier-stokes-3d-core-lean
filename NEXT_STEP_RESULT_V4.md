# V4 · Sharp Lamb-vector bound at fixed speed and helicity

**17/17 public and 70/70 private theorems verified in Lean 4.37.1.** The one new public theorem is [`ns3d_lamb_helicity_sharp`](NavierStokes3DCore.lean#L1266). It bounds every linear combination of two quantities measured along the Lamb vector. Lean also proves which velocities attain the bound and that every intermediate value occurs.

For the [V3 midpoint gradient](NEXT_STEP_RESULT_V3.md#exact-integer-witnesses), fix squared speed $51$ and helicity density $2$. The exact real range of the strain quadratic form on the Lamb vector is **$[-600,200]$**. Only the velocity direction changes. The entire gradient, including its vorticity, stretching, tilting and cubic strain, stays fixed.

## The inequality

Let $A_{ij}=\partial_j u_i$ at one point, with $\operatorname{tr} A=0$. Use $B=A+A^{\mathsf T}$ and compute $w$ from the same matrix. With $u$ the velocity at that point, define

$$
\begin{aligned}
w&=(A_{32}-A_{23},\, A_{13}-A_{31},\, A_{21}-A_{12}),&
W&=|w|^2,\\
G&=\|A\|_F^2,& P&=w\cdot Aw,\\
L&=|w\times Aw|^2,& D&=(2G-W)W^2-3P^2-4L,\\
H&=w\cdot u,& x&=w\times u,\qquad X=|x|^2=W|u|^2-H^2.
\end{aligned}
$$

Here $H$ is helicity density and $x$ is the Lamb vector. Write

$$
\begin{aligned}
J&=W x\cdot Bx+PX=2W x\cdot Ax+PX,\\
F&=2W x\cdot Au-WX-2H x\cdot Aw=-(w\times x)\cdot Bx.
\end{aligned}
$$

$J$ centers the strain along $x$. In $F$, the convective acceleration $Au=(u\cdot\nabla)u$ is contracted with $x$. The two subtractions remove the skew contribution and the part due to velocity parallel to $w$.

For **arbitrary weights** $a,b$, Lean proves $D\ge0$ and

$$
\boxed{(aJ+bWF)^2\le (a^2+Wb^2)X^2D.}
$$

The exact difference between the right and left sides is **$W(aF-bJ)^2$**. Equality holds **if and only if $aF=bJ$**, including when $W=0$. The proof works over a linearly ordered commutative ring. It uses no division, square roots or spectral assumptions.

For $a=1,b=0$ the bound gives the real interval

$$
\frac{X(-P-\sqrt D)}{2W}\le x\cdot Ax\le
\frac{X(-P+\sqrt D)}{2W}\qquad (W>0).
$$

When $X=0$ or $D=0$, both $J$ and $F$ vanish. If $W=0$, then $w=x=0$ and the polynomial statement is still exact. Zero weights give equality for every velocity.

## Why the remainder is exact

The [shear identity](NavierStokes3DCore.lean#L1205) uses $(A-A^{\mathsf T})u=x$, $Bw=2Aw$ and $w\times x=Hw-Wu$. These reduce $F$ to the transverse shear $-(w\times x)\cdot Bx$.

Set $c=2G-W$, $v=Bw$, $z=Bx$ and $q=w\cdot x$. The [matrix identity](NavierStokes3DCore.lean#L1159) holds even before imposing $q=0$.

$$
W|z|^2+X|v|^2-cWX+(w\cdot v)(x\cdot z)-(w\cdot z)^2
=q(2v\cdot z-cq).
$$

Now $q=0$. The Gram determinant gives $F^2=WX|z|^2-W(x\cdot z)^2-X(w\cdot z)^2$. Substituting $w\cdot v=2P$ and $W|v|^2=4P^2+4L$ yields the [exact ellipse](NavierStokes3DCore.lean#L1171)

$$
J^2+WF^2=X^2D.
$$

The [projection proof](NavierStokes3DCore.lean#L1237) expands $(aJ+bWF)^2+W(aF-bJ)^2=(a^2+Wb^2)(J^2+WF^2)$. For positive $W$ the gap vanishes precisely when its squared factor vanishes. For zero $W$ the proof establishes $J=F=0$ directly.

## Sharpness for each fixed gradient

The two private converse proofs work over a linearly ordered field with an explicit hypothesis that every nonnegative element has a square root. Fix **any** trace-free $A$ with $W>0$, squared speed $V$ and helicity density $H$ satisfying $X=WV-H^2\ge0$.

1. [Every point on the ellipse occurs.](NavierStokes3DCore.lean#L1525) Choose a unit vector $e\perp w$ and put $y=w\times e$. Let $(j,f)$ be the centered strain and shear for $x=e$, so $j^2+Wf^2=D$. The [rotation calculation](NavierStokes3DCore.lean#L1312) for $x=r e+s y$ gives

   $$
   J=mj-Wnf,\qquad F=mf+nj,\qquad
   m=r^2-Ws^2,\quad n=2rs.
   $$

   If $D>0$, [invert the two scalar equations](NavierStokes3DCore.lean#L1413) to get $m^2+Wn^2=X^2$. The [half-angle construction](NavierStokes3DCore.lean#L1376) solves $2r^2=X+m$, $2Ws^2=X-m$ and chooses the sign of $s$ so $2rs=n$. If $D=0$, take $r^2=X$ and $s=0$. Finally [reconstruct](NavierStokes3DCore.lean#L1501) $u=(Hw-w\times x)/W$. Lean verifies $|u|^2=V$, $w\cdot u=H$ and $w\times u=x$.

2. [Every value in the projected interval occurs.](NavierStokes3DCore.lean#L1564) For $a^2+Wb^2>0$ and a prescribed $t$ satisfying $t^2\le(a^2+Wb^2)X^2D$, take $Wg^2=(a^2+Wb^2)X^2D-t^2$. Solve $aJ+bWF=t$ and $aF-bJ=g$. The resulting pair lies on the ellipse, so the first construction gives the desired velocity. This includes both endpoints.

### Four exact integer witnesses

The [kernel-checked example](NavierStokes3DCore.lean#L1598) uses

$$
A=\begin{pmatrix}2&2&0\\2&-1&1\\0&3&-1\end{pmatrix},
\qquad w=(2,0,0),\qquad (G,W,P,L,D)=(24,4,8,64,256).
$$

Here $(w\times Bw)\cdot B^2w=512$, so [V3](NEXT_STEP_RESULT_V3.md) is strict. All four velocities have $(V,H,X)=(51,2,200)$.

| $u$ | $x\cdot Ax$ | $J$ | $F$ | $-7J+12WF$ |
|---|---:|---:|---:|---:|
| $(1,5,5)$ | −600 | −3,200 | 0 | 22,400 |
| $(1,5,-5)$ | 200 | 3,200 | 0 | −22,400 |
| $(1,7,1)$ | −312 | −896 | 1,536 | 80,000 |
| $(1,-1,7)$ | −88 | 896 | −1,536 | −80,000 |

The first pair gives both endpoints for $J$. The second pair gives both endpoints for $a=-7,b=12$, since $a^2+Wb^2=625$ and $X^2D=3{,}200^2$. The leading coefficient cannot be reduced. For the projection onto $J$ the last two rows have positive gap $4\cdot1{,}536^2$, so the coefficient of the square remainder cannot be increased either.

## Local verification · 2026-12-30

| Named theorems | Verified | No axioms | Only `propext` | Standard three |
|---|---:|---:|---:|---:|
| Public | 17/17 | 6 | 4 | 7 |
| Private | 70/70 | 20 | 1 | 49 |

- Lean 4.37.1, `arm64-apple-darwin24.6.0`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Direct checks in the workspace and `repo/` both exited 0 with no diagnostics.
- Source size of 2,277 lines and 98,958 bytes. SHA-256 `6b13d254b49355fbd33afeef0b46662f6c16f6e65fccd55cf3cf9b245a145689`. The two Lean files and the two V4 reports are byte-identical in their respective pairs.
- All 74 V3 declarations and proofs are preserved byte for byte, and all 74 earlier axiom reports match the [V3 baseline](NEXT_STEP_RESULT_V3.md). V4 adds one public theorem and 12 private lemmas.
- The source scan outside comments found zero `import`, `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`, `implemented_by`, `opaque` or `set_option` tokens.
- Ten additional Lean checks via stdin applied the public equality criterion to the four witnesses, a strict case, pure shear, parallel velocity, zero weights, zero curl and zero transverse defect.
- Independent integer arithmetic checked all $3^8$ choices of the first eight row-major entries in $\{-1,0,1\}$ with $A_{33}=-A_{11}-A_{22}$ and all $3^3$ velocities in the same range. All 177,147 pairs satisfied both identities. Five weight pairs $(1,0),(0,1),(-7,12),(1,-1),(0,0)$ gave 885,735 checks of the inequality, gap and equality condition. For $(1,0)$ there were 49,339 equalities and 127,808 strict cases.
- Dedicated temporary files stayed below 1 MiB. No installation, Lake build or `.olean` output. The repository manifest covers the updated source, README and V4 report.

```text
'NavierStokes3DCore.ns3d_lamb_helicity_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run from the workspace root to check both files and the manifest.

```sh
set -e
f=NavierStokes3DCore.lean
lean --version
lean -DautoImplicit=false -DwarningAsError=true "$f"
(cd repo && lean -DautoImplicit=false -DwarningAsError=true "$f")
cmp "$f" "repo/$f"
cmp NEXT_STEP_RESULT_V4.md repo/NEXT_STEP_RESULT_V4.md
(cd repo && shasum -a 256 -c SHA256SUMS.txt)
```

Append the audit commands to the same Lean input so the private proofs remain visible.

```sh
f=NavierStokes3DCore.lean
{
  cat "$f"
  echo 'namespace NavierStokes3DCore'
  awk '/^theorem / {print "#print axioms " $2}
       /^private theorem / {print "#print axioms " $3}' "$f"
  echo '#check ns3d_lamb_helicity_sharp'
  echo '#check lamb_helicity_attainment'
  echo '#check lamb_projection_attainment'
  echo 'end NavierStokes3DCore'
} | lean -DautoImplicit=false -DwarningAsError=true --stdin
```

**Scope.** V4 adds pointwise algebra to this core. It makes no claim of literature priority, time evolution, or a solution to the Navier–Stokes Millennium problem. All work stayed local. No commit or push was made.
