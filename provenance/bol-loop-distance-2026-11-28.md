# Bol loops are not quadratic

**Theorem.** For every \(m\ge 2\) there are two nonisomorphic left Bol loops on the same set of \(n=2^{m+1}\) elements whose multiplication tables differ in exactly \(n\) cells. For \(m\ge3\) both loops can be chosen nonassociative.

Thus the answer to Aleš Drápal’s question “Are Bol loops quadratic?” is **no**. In the question, a class is quadratic if there exists a constant \(\alpha>0\) such that any two members on the same \(n\)-element set at table distance less than \(\alpha n^2\) are isomorphic. Here the table distance counts ordered pairs on which the operations disagree.

## Construction

Let \(V=\mathbb F_2^m\), let \(\lambda:V\to\mathbb F_2\) be projection onto the first coordinate, and let \(h:V\to\mathbb F_2\) be any function satisfying \(h(0)=0\). On \(Q=V\times\mathbb F_2\), define
\[
 (x,a)*_h(y,b)=(x+y,\ a+b+h(x)\lambda(y)).
\]
The identity is \(e=(0,0)\). Given a product and either input, the first coordinate uniquely determines the missing vector. The second coordinate then uniquely determines the missing bit. Thus this operation is a loop.

### The left Bol identity

For \(X=(x,a),Y=(y,b),Z=(z,c)\), the left Bol identity is
\[
 X*_h\bigl(Y*_h(X*_h Z)\bigr)
   =\bigl(X*_h(Y*_h X)\bigr)*_h Z.
\]
Both first coordinates are \(y+z\). On the left the second coordinate is
\[
 b+c+h(x)\lambda(z)+h(y)\lambda(x+z)+h(x)\lambda(y+x+z).
\]
On the right it is
\[
 b+c+h(y)\lambda(x)+h(x)\lambda(y+x)+h(y)\lambda(z).
\]
The two agree by linearity of \(\lambda\) and cancellation in characteristic two. No additivity assumption on \(h\) was used.

### Two nonisomorphic tables

Take \(p=(1,0,\ldots,0)\). Compare \(h=0\), which gives the additive elementary abelian group, with \(h=\mathbf1_{\{p\}}\).

Every element of the first loop squares to \(e\). In the second loop, \((p,0)*_h(p,0)=(0,1)\). An isomorphism preserves the identity and all squares, so the loops are nonisomorphic.

The tables differ exactly when \(x=p\) and \(\lambda(y)=1\). There are two choices of the row \((p,a)\) and \(n/2\) choices of the column \((y,b)\), hence precisely \(n\) differences. The fraction of changed entries is \(1/n\). Given any \(\alpha>0\), take \(n>1/\alpha\) to get a nonisomorphic pair at distance strictly less than \(\alpha n^2\). This disproves quadraticity. Taking the two opposite multiplications transposes both tables and proves the same statement under the right Bol convention. \(\square\)

## Both loops can be nonassociative

For \(m\ge3\), choose distinct \(p,q\in V\) with \(\lambda(p)=\lambda(q)=1\). Use \(h_1=\mathbf1_{\{p\}}\) and \(h_2=\mathbf1_{\{p,q\}}\). The operations differ only on the two rows over \(q\), in half of each row, so their distance is again \(n\).

For a general \(h\), the second coordinates of \((X*_h Y)*_h Z\) and \(X*_h(Y*_h Z)\) differ by
\[
 \bigl(h(x+y)+h(x)+h(y)\bigr)\lambda(z).
\]
Since \(\lambda\ne0\), associativity is equivalent to additivity of \(h\). A nonzero additive function \(V\to\mathbb F_2\) takes the value \(1\) at exactly \(2^{m-1}\) vectors. The functions \(h_1,h_2\) have supports of sizes one and two, both smaller than \(2^{m-1}\). Thus both loops are nonassociative. They are nonisomorphic because \((x,a)*_h(x,a)=(0,h(x)\lambda(x))\), so exactly two elements have a nonidentity square for \(h_1\), versus four for \(h_2\).

## Problem and prior work

Left to Solve’s public catalogue links the list of problems in loop theory through its unformalized Wikipedia collection. The cited section lists the Bol and Moufang questions separately. This proof resolves the Bol question. [Registry source](https://github.com/lefttosolve2/open-math-agents/blob/main/data/extra.json) · [Problem statement](https://en.wikipedia.org/wiki/List_of_problems_in_loop_theory_and_quasigroup_theory#Are_two_Bol_loops_with_similar_multiplication_tables_isomorphic?)

In Remark 5.5 of a 2004 paper, Petr Vojtěchovský gave two order-eight examples at distance eight from the group \(C_4\times C_2\). Those examples rule out a particular constant. The family above makes the normalized distance tend to zero. A search of the public registry and the literature on November 28, 2026 found no earlier submission or publication resolving this Bol distance question. The searches do not establish priority. [Vojtěchovský, *A class of Bol loops with a subgroup of index two*](https://dml.cz/handle/10338.dmlcz/119465)
