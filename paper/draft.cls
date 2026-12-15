% Shared manuscript class. Maintain only in ai-prompts, never through a project link.
\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{draft}[2026/09/16 Shared mathematical manuscript class]

% 1. Public options: print (12pt), wide (10pt), screen (14pt), chinese, eng.
% English is the default. Chinese manuscripts use XeLaTeX or LuaLaTeX.
\newif\ifdraftscreen
\newif\ifdraftwide
\newif\ifdraftchinese
\DeclareOption{print}{\draftscreenfalse}
\DeclareOption{wide}{\draftwidetrue}
\DeclareOption{screen}{\draftscreentrue}
\DeclareOption{chinese}{\draftchinesetrue}
\DeclareOption{eng}{\draftchinesefalse}
\DeclareOption*{\ClassError{draft}{Unknown option: \CurrentOption}{Use print, wide, screen, chinese, or eng.}}
\ProcessOptions\relax
\ifdraftscreen
  \LoadClass[14pt]{extarticle}
\else
  \ifdraftwide\LoadClass[10pt]{article}\else\LoadClass[12pt]{article}\fi
\fi

% 2. Fonts and page layout.
\RequirePackage{iftex}
\ifdraftchinese
  \ifPDFTeX
    \ClassError{draft}{Chinese requires XeLaTeX or LuaLaTeX}{Change the compiler.}
  \else
    \RequirePackage[fontset=fandol,scheme=plain]{ctex}
  \fi
\else
  \RequirePackage[T1]{fontenc}
  \RequirePackage{lmodern}
\fi
\RequirePackage{geometry}
\ifdraftscreen
  \geometry{screen,left=0.37in,right=0.37in,top=0.45in,bottom=0.3in}
  \RequirePackage{titlesec}
  \newcommand{\sectionbreak}{\clearpage}
  \newcommand{\subsectionbreak}{\clearpage}
  \pagestyle{empty}
\else
  \geometry{letterpaper,textwidth=6.5in,textheight=9in,left=1in,top=1in,headheight=0pt,headsep=0pt,footskip=0.25in}
\fi
\date{}
\emergencystretch=2em
\RequirePackage{microtype}

% 3. Mathematical typesetting, lists, tables, figures and algorithms.
\RequirePackage{amsmath,amssymb,amsthm,mathtools,mathrsfs,euscript,bm,stmaryrd}
\allowdisplaybreaks
\RequirePackage{enumitem}
\setlist{nosep,leftmargin=*}
\RequirePackage{booktabs,array}
\RequirePackage{graphicx,xcolor,caption,subcaption}
\RequirePackage{algorithm,algorithmic}
\RequirePackage{tikz}
\usetikzlibrary{arrows.meta,positioning,patterns}

% 4. Bibliography and hyperlinks. Manuscripts select their .bib and .bst files
% explicitly with standard LaTeX commands; the class contains no filesystem paths.
\RequirePackage[numbers,sort&compress]{natbib}
\RequirePackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=blue,urlcolor=cyan,citecolor=cyan}
\RequirePackage[capitalize,nameinlink]{cleveref}
\RequirePackage{aliascnt}

% 5. Numbered environments. Lemmas, propositions and corollaries share the
% theorem sequence while retaining their own types in cleveref references.
\newtheorem{theorem}{Theorem}[section]
\newaliascnt{lemma}{theorem}
\newtheorem{lemma}[lemma]{Lemma}
\aliascntresetthe{lemma}
\newaliascnt{corollary}{theorem}
\newtheorem{corollary}[corollary]{Corollary}
\aliascntresetthe{corollary}
\newaliascnt{proposition}{theorem}
\newtheorem{proposition}[proposition]{Proposition}
\aliascntresetthe{proposition}
\theoremstyle{remark}
\newtheorem{remark}{Remark}[section]
\newtheorem{conclusion}[remark]{Conclusion}
\newtheorem{condition}{Condition}[section]
\theoremstyle{definition}
\newtheorem{definition}{Definition}[section]
\newtheorem{example}{Example}[section]
\theoremstyle{plain}
\newtheorem{assumption}{Assumption}[section]
\newtheorem{problem}{Problem}
\numberwithin{equation}{section}

% 6. Cross-reference names and equation formatting.
\crefname{section}{section}{sections}
\crefname{subsection}{subsection}{subsections}
\Crefname{section}{Section}{Sections}
\Crefname{subsection}{Subsection}{Subsections}
\crefname{lemma}{Lemma}{Lemmas}
\Crefname{lemma}{Lemma}{Lemmas}
\crefname{corollary}{Corollary}{Corollaries}
\Crefname{corollary}{Corollary}{Corollaries}
\crefname{proposition}{Proposition}{Propositions}
\Crefname{proposition}{Proposition}{Propositions}
\crefname{assumption}{Assumption}{Assumptions}
\Crefname{assumption}{Assumption}{Assumptions}
\crefname{condition}{Condition}{Conditions}
\Crefname{condition}{Condition}{Conditions}
\crefname{appendix}{Appendix}{Appendices}
\Crefname{appendix}{Appendix}{Appendices}
\Crefname{figure}{Figure}{Figures}
\crefdefaultlabelformat{#2\textup{#1}#3}
\crefformat{equation}{\textup{#2(#1)#3}}
\crefrangeformat{equation}{\textup{#3(#1)#4--#5(#2)#6}}
\crefmultiformat{equation}{\textup{#2(#1)#3}}{ and \textup{#2(#1)#3}}
  {, \textup{#2(#1)#3}}{ and \textup{#2(#1)#3}}
\crefrangemultiformat{equation}{\textup{#3(#1)#4--#5(#2)#6}}
  { and \textup{#3(#1)#4--#5(#2)#6}}
  {, \textup{#3(#1)#4--#5(#2)#6}}{ and \textup{#3(#1)#4--#5(#2)#6}}
\Crefformat{equation}{#2Equation~\textup{(#1)}#3}
\Crefrangeformat{equation}{Equations~\textup{#3(#1)#4--#5(#2)#6}}
\Crefmultiformat{equation}{Equations~\textup{#2(#1)#3}}{ and \textup{#2(#1)#3}}
  {, \textup{#2(#1)#3}}{ and \textup{#2(#1)#3}}
\Crefrangemultiformat{equation}{Equations~\textup{#3(#1)#4--#5(#2)#6}}
  { and \textup{#3(#1)#4--#5(#2)#6}}
  {, \textup{#3(#1)#4--#5(#2)#6}}{ and \textup{#3(#1)#4--#5(#2)#6}}
\endinput
